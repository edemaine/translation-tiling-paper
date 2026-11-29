import TranslationTiling.FiniteCompiler.Effective.RankedAxisStates
import TranslationTiling.Compiler.EffectiveArithmetic
import TranslationTiling.FiniteCompiler.Effective.BitCode

namespace TranslationTiling.FiniteCompiler.RankedAxis

open scoped BigOperators
open TranslationTiling.Compiler.Effective TranslationTiling.FiniteCompiler.Effective

def weight {m : ℕ} (s : Fin m → State) : ℕ := ∑ i, rank (s i)

abbrev Word (m w : ℕ) := {s : Fin m → State // weight s = w}

def Reads {m w : ℕ} (a : Fin m → Flags) (s : Word m w) : Prop :=
  ∀ i, available (a i) (s.val i) = true

theorem model_reads_iff {m w : ℕ} (s t : Word m w) :
    Reads (fun i => modelFlags (t.val i)) s ↔ s = t := by
  constructor
  · intro h
    have hle (i : Fin m) := (model_rank_mono (h i)).1
    have he : ∑ i, rank (s.val i) = ∑ i, rank (t.val i) := s.property.trans t.property.symm
    apply Subtype.ext
    funext i
    by_contra hn
    have hlt : rank (s.val i) < rank (t.val i) :=
      lt_of_le_of_ne (hle i) (fun e => hn ((model_rank_mono (h i)).2 e))
    exact (Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hlt⟩).ne he
  · rintro rfl i
    exact model_available _

private theorem fill_weight {m : ℕ} (a : Fin m → Flags) (I : Finset (Fin m)) (w : ℕ)
    (hw : w ≤ ∑ i ∈ I, maxRank (a i)) :
    ∃ f : Fin m → State, (∑ i ∈ I, rank (f i)) = w ∧
      ∀ i ∈ I, available (a i) (f i) = true := by
  induction I using Finset.induction_on generalizing w with
  | empty =>
    have : w = 0 := by simpa using hw
    subst w
    exact ⟨fun _ => 0, by simp⟩
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi] at hw
    let v := min w (maxRank (a i))
    obtain ⟨s, hs, ha⟩ := available_at (a i) (min_le_right w _)
    have hr : w - v ≤ ∑ j ∈ I, maxRank (a j) := by
      dsimp [v]
      omega
    obtain ⟨f, hf, hfa⟩ := ih (w-v) hr
    classical
    refine ⟨Function.update f i s, ?_, ?_⟩
    · rw [Finset.sum_insert hi, Function.update_self, hs]
      have hh : (∑ j ∈ I, rank (Function.update f i s j)) = ∑ j ∈ I, rank (f j) :=
        Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
      rw [hh, hf]
      exact Nat.add_sub_of_le (min_le_left w _)
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa only [Function.update_self] using ha
      · simpa only [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)] using hfa j hj

def capWeight {m : ℕ} (c : Fin m → Cap) : ℕ := ∑ i, capRank (c i)

theorem exists_reads {m w : ℕ} (a : Fin m → Flags)
    (h : ∀ c : Fin m → Cap, capWeight c < w → ∃ i, hits (c i) (a i) = true) :
    ∃ s : Word m w, Reads a s := by
  have hw : w ≤ ∑ i, maxRank (a i) := by
    by_contra! hlt
    choose c hc using fun i => exact_cap (a i)
    have he : capWeight c = ∑ i, maxRank (a i) :=
      Finset.sum_congr rfl fun i _ => (hc i).2
    obtain ⟨i, hi⟩ := h c (he.trans_lt hlt)
    rw [(hc i).1] at hi
    contradiction
  obtain ⟨f, hf, ha⟩ := fill_weight a Finset.univ w hw
  exact ⟨⟨f, hf⟩, fun i => ha i (Finset.mem_univ _)⟩

theorem model_hits {m w : ℕ} (s : Word m w) (c : Fin m → Cap)
    (hc : capWeight c < w) : ∃ i, hits (c i) (modelFlags (s.val i)) = true := by
  by_contra! h
  have hle (i : Fin m) : rank (s.val i) ≤ capRank (c i) := by
    rw [← model_rank]
    exact cap_bound _ _ (Bool.eq_false_of_not_eq_true (h i))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hle i)
  exact (not_lt_of_ge (s.property.symm.trans_le hs)) hc

/-- Base-fifteen numeral for a slot in a packed digit. -/
def stateDigit (u i : ℕ) : ℕ := u / 15^i % 15

@[fun_prop] theorem stateDigit_primrec : Primrec (fun z : ℕ × ℕ => stateDigit z.1 z.2) := by
  unfold stateDigit
  fun_prop

@[fun_prop] theorem stateRank_primrec : Primrec stateRank := by
  unfold stateRank
  fun_prop

def numericalWeight (m u : ℕ) : ℕ := ((List.range m).map fun i => stateRank (stateDigit u i)).sum

private theorem primrec_sum : Primrec (List.sum : List ℕ → ℕ) := by
  have hstep : Primrec (fun p : List ℕ × (ℕ × ℕ) => p.2.1+p.2.2) := by fun_prop
  have h : Primrec (fun l : List ℕ => l.foldr (· + ·) 0) :=
    Primrec.list_foldr Primrec.id (Primrec.const (0:ℕ)) hstep.to₂
  apply h.of_eq
  intro l
  induction l with
  | nil => rfl
  | cons x l ih => simpa only [List.sum_cons, List.foldr_cons, ih]

@[fun_prop] theorem numericalWeight_primrec :
    Primrec (fun z : ℕ × ℕ => numericalWeight z.1 z.2) := by
  unfold numericalWeight
  apply primrec_sum.comp
  exact mapList (by fun_prop) (by fun_prop)

def wordCodes (m w : ℕ) : List ℕ :=
  (List.range (15^m)).filter fun u => decide (numericalWeight m u = w)

def radix (m w : ℕ) : ℕ := (wordCodes m w).length

@[fun_prop] theorem wordCodes_primrec :
    Primrec (fun z : ℕ × ℕ => wordCodes z.1 z.2) := by
  unfold wordCodes
  exact filterList (f := fun z : ℕ × ℕ => List.range (15^z.1))
    (p := fun z u => numericalWeight z.1 u = z.2) (by fun_prop) (by fun_prop)

@[fun_prop] theorem radix_primrec : Primrec (fun z : ℕ × ℕ => radix z.1 z.2) :=
  Primrec.list_length.comp wordCodes_primrec

def peakWeight (m : ℕ) : ℕ :=
  (List.range (3*m+1)).foldl (fun best w => if radix m best < radix m w then w else best) 0

@[fun_prop] theorem peakWeight_primrec : Primrec peakWeight := by
  unfold peakWeight
  have hstep : Primrec (fun p : ℕ × (ℕ × ℕ) =>
      if radix p.1 p.2.1 < radix p.1 p.2.2 then p.2.2 else p.2.1) := by fun_prop
  exact Primrec.list_foldl (by fun_prop) (Primrec.const (0:ℕ)) hstep.to₂

theorem peakWeight_le (m : ℕ) : peakWeight m ≤ 3*m := by
  unfold peakWeight
  have hb (l : List ℕ) (a : ℕ) (ha : a ≤ 3*m) (hl : ∀ i ∈ l, i ≤ 3*m) :
      l.foldl (fun best w => if radix m best < radix m w then w else best) a ≤ 3*m := by
    induction l generalizing a with
    | nil => exact ha
    | cons w ws ih =>
      rw [List.foldl_cons]
      exact ih _ (by split; exact hl _ (List.mem_cons_self ..); exact ha)
        (fun i hi => hl _ (List.mem_cons_of_mem _ hi))
  exact hb _ 0 (Nat.zero_le _) (fun i hi => Nat.lt_succ_iff.mp (List.mem_range.mp hi))

private theorem fold_peak (m : ℕ) (xs : List ℕ) (best : ℕ) :
    let p := xs.foldl (fun a b => if radix m a < radix m b then b else a) best
    radix m best ≤ radix m p ∧ ∀ w ∈ xs, radix m w ≤ radix m p := by
  induction xs generalizing best with
  | nil => simp
  | cons w xs ih =>
    let next := if radix m best < radix m w then w else best
    have hbest : radix m best ≤ radix m next := by
      by_cases h : radix m best < radix m w
      · simpa only [next, if_pos h] using h.le
      · simp [next,h]
    have hw : radix m w ≤ radix m next := by
      by_cases h : radix m best < radix m w
      · simp [next,h]
      · simpa [next,h] using Nat.le_of_not_gt h
    obtain ⟨hb,hn⟩ := ih next
    change radix m best ≤ _ ∧ _
    rw [List.foldl_cons]
    exact ⟨hbest.trans hb, fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hw.trans hb
      · exact hn u hu⟩

theorem radix_le_peak {m w : ℕ} (h : w ≤ 3*m) :
    radix m w ≤ radix m (peakWeight m) :=
  (fold_peak m (List.range (3*m+1)) 0).2 w (List.mem_range.mpr (by omega))

private theorem range_rank_list (m u : ℕ) :
    (List.range m).map (fun i => stateRank (stateDigit u i)) =
      List.ofFn (fun i : Fin m => stateRank (stateDigit u i.val)) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]

theorem numericalWeight_le (m u : ℕ) : numericalWeight m u ≤ 3*m := by
  rw [numericalWeight,range_rank_list,Fin.sum_ofFn]
  calc
    _ ≤ ∑ _ : Fin m, (3:ℕ) := Finset.sum_le_sum fun i _ =>
      rank_le ⟨stateDigit u i.val, Nat.mod_lt _ (by decide)⟩
    _ = _ := by simp [Nat.mul_comm]

theorem radix_eq_card (m w : ℕ) :
    radix m w = ((Finset.range (15^m)).filter fun u => numericalWeight m u = w).card := by
  have hn : (wordCodes m w).Nodup := (List.nodup_range).filter _
  rw [radix, ← List.toFinset_card_of_nodup hn]
  congr 1
  ext i
  simp [wordCodes]

theorem radix_le (m w : ℕ) : radix m w ≤ 15^m := by
  rw [radix_eq_card]
  exact (Finset.card_filter_le (s := Finset.range (15^m)) (fun u => numericalWeight m u = w)).trans_eq
    (Finset.card_range (15^m))

theorem pow_le_peak (m : ℕ) : 15^m ≤ (3*m+1)*radix m (peakWeight m) := by
  have hc := Finset.card_eq_sum_card_fiberwise
    (f := numericalWeight m) (s := Finset.range (15^m)) (t := Finset.range (3*m+1))
    (by intro u _; exact Finset.mem_range.mpr (by have := numericalWeight_le m u; omega))
  simp only [Finset.card_range, ← radix_eq_card] at hc
  calc
    15^m = ∑ w ∈ Finset.range (3*m+1), radix m w := hc
    _ ≤ ∑ _ ∈ Finset.range (3*m+1), radix m (peakWeight m) :=
      Finset.sum_le_sum fun w hw => radix_le_peak (Nat.le_of_lt_succ (Finset.mem_range.mp hw))
    _ = _ := by simp

noncomputable def wordNumber (m w : ℕ) : Word m w ≃ Fin (radix m w) := by
  let flat : (Fin m → State) ≃ Fin (15^m) := finFunctionFinEquiv
  have he (u : Fin (15^m)) : weight (flat.symm u) = numericalWeight m u.val := by
    rw [numericalWeight,range_rank_list,Fin.sum_ofFn]
    rfl
  let a : Word m w ≃ {u : ℕ // u ∈ wordCodes m w} :=
    { toFun := fun f => ⟨(flat f.val).val, by
        simp only [wordCodes,List.mem_filter,List.mem_range,decide_eq_true_eq]
        refine ⟨(flat f.val).isLt,?_⟩
        rw [← he (flat f.val),Equiv.symm_apply_apply]
        exact f.property⟩
      invFun := fun u =>
        let hu := (List.mem_filter.mp u.property)
        let i : Fin (15^m) := ⟨u.val,List.mem_range.mp hu.1⟩
        ⟨flat.symm i,(he i).trans (of_decide_eq_true hu.2)⟩
      left_inv := fun f => Subtype.ext (flat.symm_apply_apply f.val)
      right_inv := fun u => Subtype.ext (congrArg Fin.val (flat.apply_symm_apply
        ⟨u.val, List.mem_range.mp ((List.mem_filter.mp u.property).1)⟩)) }
  let xs := wordCodes m w
  let b : {u : ℕ // u ∈ xs} ≃ Fin xs.length :=
    { toFun := fun u => ⟨xs.idxOf u.val,List.idxOf_lt_length_of_mem u.property⟩
      invFun := fun i => ⟨xs[i.val],List.getElem_mem i.isLt⟩
      left_inv := fun u => Subtype.ext (List.getElem_idxOf (List.idxOf_lt_length_of_mem u.property))
      right_inv := fun i => Fin.ext (((List.nodup_range).filter _).idxOf_getElem i.val i.isLt) }
  exact a.trans b

def numericalWord (m w j i : ℕ) : ℕ := stateDigit ((wordCodes m w).getD j 0) i

@[fun_prop] theorem numericalWord_primrec :
    Primrec (fun z : ℕ × ℕ × ℕ × ℕ => numericalWord z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold numericalWord
  fun_prop

theorem numericalWord_correct (m w : ℕ) (j : Fin (radix m w)) (i : Fin m) :
    numericalWord m w j.val i.val = (((wordNumber m w).symm j).val i).val := by
  rw [numericalWord,List.getD_eq_getElem _ _ j.isLt]
  rfl

noncomputable def codeWord (k m w : ℕ) : Fin ((radix m w)^k) ≃ (Fin k → Word m w) :=
  finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => (wordNumber m w).symm)

theorem codeWord_value (k m w : ℕ) (u : Fin ((radix m w)^k)) (d : Fin k) (i : Fin m) :
    ((codeWord k m w u d).val i).val =
      numericalWord m w (u.val / (radix m w)^d.val % (radix m w)) i.val := by
  let j : Fin (radix m w) := finFunctionFinEquiv.symm u d
  exact (numericalWord_correct m w j i).symm

end TranslationTiling.FiniteCompiler.RankedAxis
