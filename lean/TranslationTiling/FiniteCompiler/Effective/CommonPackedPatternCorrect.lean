import TranslationTiling.FiniteCompiler.Effective.CommonPackedPatternData
import TranslationTiling.FiniteCompiler.Effective.GuardedNumericalCorrect

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight

open PairSmall (Code pEquiv qEquiv)
open EightSmall Effective Compiler.Effective
open Packed (code rawBadQuery)
open scoped Classical

noncomputable section

local instance packedPatternCorrectFrame : SeedFrame := compactSeedFrame
local instance packedPatternCorrectPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance packedPatternCorrectPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

variable {T : LeanWang.TileSet} {D : ℕ} (C : Code T D)
local instance packedPatternCorrectAlphabet : AlphabetFamily (system C) := EightSmall.family C

def testMask (p : PartialTest (system C)) : RawMask :=
  List.ofFn fun i => if h : i ∈ p.columns then some (p.label ⟨i,h⟩).val else none

theorem testMask_get (p : PartialTest (system C)) (i : Column (system C)) :
    (testMask C p).getD i.val none =
      if h : i ∈ p.columns then some (p.label ⟨i,h⟩).val else none := by
  rw [testMask,List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt),
    List.getElem_ofFn]

theorem mask_of_pattern (P : PVec) (Q : QVec) (V : CVec D) :
    testMask C (pattern C P Q V) = List.ofFn (rawSelection P Q V) := by
  apply List.ofFn_inj.mpr
  funext i
  unfold pattern PartialTest.select
  by_cases h : (selection C P Q V i).isSome
  · rw [dif_pos (by simpa using h)]
    exact ((selection_some C P Q V i ((selection C P Q V i).get h)).mp
      (Option.some_get h).symm).symm
  · rw [dif_neg (by simpa using h)]
    have he : selection C P Q V i = none := by
      cases hg : selection C P Q V i <;> simp_all
    cases hg : rawSelection P Q V i with
    | none => rfl
    | some j =>
      have hj : j < arity D i := by
        unfold rawSelection at hg
        split at hg <;> simp_all [arity] <;> grind [Fin.isLt]
      have hh := (selection_some C P Q V i ⟨j,hj⟩).mpr hg
      simp_all

theorem mask_of_query (a b : Fin D) (z : QueryPhase) :
    testMask C (queryPattern C (z.1,z.2.1,z.2.2,a,b)) =
      ((List.ofFn (rawSelection (d:=1) (queryLabels 5 z.1 z.2.1)
        (queryLabels 7 z.1 z.2.2) (fun _ => none))).take 16) ++ [some a.val,some b.val] := by
  rw [queryPattern,mask_of_pattern]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hel : i < 18 := by simpa using hi
    let idx : Fin 18 := ⟨i,hel⟩
    simp only [List.getElem_ofFn,Prod.fst,Prod.snd]
    by_cases h : i < 16
    · have h' : i < (List.take 16 (List.ofFn (rawSelection (d:=1) (queryLabels 5 z.1 z.2.1)
          (queryLabels 7 z.1 z.2.2) (fun _ => none)))).length := by simpa using h
      simp only [List.getElem_append_left h', List.getElem_take, List.getElem_ofFn]
      change _ = rawSelection _ _ _ idx
      unfold rawSelection
      have hrole : ¬ ∃ j : Fin 2, roleEquiv.symm idx = .inr (.inr j) := by
        rintro ⟨j,hj'⟩
        have hv := congrArg (fun r => (roleEquiv r).val) hj'
        simp only [Equiv.apply_symm_apply,idx] at hv
        change i = 8+(8+j.val) at hv
        omega
      cases hv : roleEquiv.symm idx with
      | inl i => rfl
      | inr r =>
        cases r with
        | inl j => rfl
        | inr j => exact (hrole ⟨j,hv⟩).elim
    · have hh : i = 16 ∨ i = 17 := by omega
      rcases hh with rfl | rfl <;> rfl

theorem mask_of_padding (g : Fin 2) (u : Units5) (a : Fin D) :
    testMask C (padPattern C g u a) =
      ((List.ofFn (rawSelection (d:=1) (padLetter u) (fun _ => none)
        (fun _ => none))).take 16) ++ padSuffix g.val a.val := by
  rw [padPattern,mask_of_pattern]
  apply List.ext_getElem
  · fin_cases g <;> simp [padSuffix]
  · intro i hi hj
    have hel : i < 18 := by simpa using hi
    let idx : Fin 18 := ⟨i,hel⟩
    simp only [List.getElem_ofFn]
    by_cases h : i < 16
    · have h' : i < (List.take 16 (List.ofFn (rawSelection (d:=1) (padLetter u)
          (fun _ => none) (fun _ => none)))).length := by simpa using h
      simp only [List.getElem_append_left h', List.getElem_take, List.getElem_ofFn]
      change _ = rawSelection _ _ _ idx
      unfold rawSelection
      have hrole : ¬ ∃ j : Fin 2, roleEquiv.symm idx = .inr (.inr j) := by
        rintro ⟨j,hj'⟩
        have hv := congrArg (fun r => (roleEquiv r).val) hj'
        simp only [Equiv.apply_symm_apply,idx] at hv
        change i = 8+(8+j.val) at hv
        omega
      cases hv : roleEquiv.symm idx with
      | inl i => rfl
      | inr r =>
        cases r with
        | inl j => rfl
        | inr j => exact (hrole ⟨j,hv⟩).elim
    · have hh : i = 16 ∨ i = 17 := by omega
      rcases hh with rfl | rfl <;> fin_cases g <;> rfl

private theorem code_decode_getD (hn : 0 < T.length) (hcap : T.length ≤ D) (j : Fin D) :
    ((code T D hn hcap).decode j).val = T.getD j.val (T.getD 0 ⟨0,0,0,0⟩) := by
  unfold code
  dsimp only
  rw [List.getD_eq_getElem _ _ hn]
  by_cases h : j.val < T.length
  · rw [dif_pos h,List.getD_eq_getElem _ _ h]
  · rw [dif_neg h,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega),Option.getD_none]

theorem rawMask_membership (hn : 0 < T.length) (hcap : T.length ≤ D) (m : RawMask) :
    m ∈ rawGuardedMasks T D ↔
      ∃ p ∈ patterns (code T D hn hcap), testMask (code T D hn hcap) p = m := by
  let c := code T D hn hcap
  have hbad (z : QueryPhase) (a b : Fin D) :
      rawBadQuery z.1.val (T.getD a.val (T.getD 0 ⟨0,0,0,0⟩))
        (T.getD b.val (T.getD 0 ⟨0,0,0,0⟩)) ↔ badQuery c (z.1,z.2.1,z.2.2,a,b) := by
    rw [← code_decode_getD hn hcap a,← code_decode_getD hn hcap b]
    rcases z with ⟨j,u,v⟩
    fin_cases j <;> simp [rawBadQuery,badQuery,Sudoku.PairBoard.QueryMatch,c,
      Fin.ext_iff,Subtype.ext_iff]
  change _ ↔ ∃ p ∈ patterns c, testMask c p = m
  have hu : used c = T.length := by
    apply if_pos
    intro t
    exact List.idxOf_lt_length_of_mem t.property
  simp only [rawGuardedMasks,rawQueries,padding,padTemplates,min_eq_left hcap,
    arithmeticMasks,guardTemplates,patterns,List.mem_append,List.mem_map,
    List.mem_flatMap,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and,
    List.mem_filter,List.mem_range,decide_eq_true_eq,queryUsed,hu,or_assoc]
  constructor
  · rintro (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩|⟨_,⟨z,rfl⟩,a,ha,b,⟨hb,h⟩,rfl⟩|⟨_,⟨⟨g,u⟩,rfl⟩,j,hj,rfl⟩)
    · exact ⟨_,Or.inl ⟨j,hj,rfl⟩,mask_of_pattern c _ _ _⟩
    · exact ⟨_,Or.inr (Or.inl ⟨j,hj,rfl⟩),mask_of_pattern c _ _ _⟩
    · let x : Fin D := ⟨a,ha.trans_le hcap⟩
      let y : Fin D := ⟨b,hb.trans_le hcap⟩
      exact ⟨_,Or.inr (Or.inr (Or.inl ⟨(z.1,z.2.1,z.2.2,x,y),
        ⟨ha,hb,(hbad z x y).mp h⟩,rfl⟩)),mask_of_query c x y z⟩
    · let a : Fin D := ⟨T.length+j,by omega⟩
      exact ⟨_,Or.inr (Or.inr (Or.inr ⟨(g,u,a),Nat.le_add_right _ _,rfl⟩)),mask_of_padding c g u a⟩
  · rintro ⟨p, (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩|⟨⟨j,u,v,a,b⟩,⟨ha,hb,h⟩,rfl⟩|⟨⟨g,u,a⟩,ha,rfl⟩),rfl⟩
    · exact Or.inl ⟨j,hj,(mask_of_pattern c (digits 5 j) (fun _ => none) (fun _ => none)).symm⟩
    · exact Or.inr (Or.inl ⟨j,hj,(mask_of_pattern c (fun _ => none) (digits 7 j) (fun _ => none)).symm⟩)
    · let z : QueryPhase := (j,u,v)
      exact Or.inr (Or.inr (Or.inl ⟨_,⟨z,rfl⟩,a.val,ha,b.val,⟨hb,(hbad z a b).mpr h⟩,
        (mask_of_query c a b z).symm⟩))
    · change T.length≤a.val at ha
      right; right; right
      refine ⟨_,⟨(g,u),rfl⟩,a.val-T.length,by omega,?_⟩
      rw [Nat.add_sub_of_le ha]
      exact (mask_of_padding c g u a).symm

theorem rawQueries_length (T : LeanWang.TileSet) (D : ℕ) :
    (rawQueries T D).length ≤ 1180+72*D^2 := by
  have hA : arithmeticMasks.length = 1180 := by
    simp only [arithmeticMasks,List.length_append,List.length_map]
    decide +kernel
  have hG : guardTemplates.length = 72 := by
    simp only [guardTemplates,List.length_map,Finset.length_toList,Finset.card_univ,
      QueryPhase,Fintype.card_prod,Fintype.card_fin]
    rw [Fintype.card_congr pEquiv,Fintype.card_congr qEquiv]
    norm_num
  unfold rawQueries
  simp only [List.length_append,hA]
  have hinner (j : ℕ) (s : RawMask) :
      ((List.range D).map fun a =>
        (((List.range D).filter (fun b => decide (rawBadQuery j
            (T.getD a (T.getD 0 ⟨0,0,0,0⟩)) (T.getD b (T.getD 0 ⟨0,0,0,0⟩))))).map
          fun b => s++[some a,some b]).length).sum ≤ D^2 := by
    calc
      _ ≤ ((List.range D).map (fun _ => D)).sum := by
        apply listSumMap_le
        intro a ha
        simp only [List.length_map]
        exact (List.length_filter_le _ _).trans_eq List.length_range
      _ = _ := by simp [pow_two]
  have houter :
      (guardTemplates.map (fun (j,s) =>
        ((List.range D).flatMap fun a =>
          ((List.range D).filter (fun b => decide (rawBadQuery j
            (T.getD a (T.getD 0 ⟨0,0,0,0⟩)) (T.getD b (T.getD 0 ⟨0,0,0,0⟩))))).map
            fun b => s++[some a,some b]).length)).sum ≤ 72*D^2 := by
    calc
      _ ≤ (guardTemplates.map (fun _ => D^2)).sum := by
        apply listSumMap_le
        rintro ⟨j,s⟩ hj
        simpa only [List.length_flatMap] using hinner j s
      _ = _ := by
        change (guardTemplates.map (Function.const _ (D^2))).sum = _
        rw [List.map_const,List.sum_replicate,hG]
        rfl
  rw [List.length_flatMap]
  exact Nat.add_le_add_left houter 1180

private def queryGuardBudget (D : ℕ) (accept : ℕ → ℕ → ℕ → Bool) : ℕ :=
  (guardTemplates.map fun (j, _) =>
    ((List.range D).map fun a =>
      ((List.range D).filter (accept j a)).length).sum).sum

private theorem rawQueries_length_of (T : LeanWang.TileSet) (D : ℕ)
    (accept : ℕ → ℕ → ℕ → Bool)
    (h : ∀ j a b, rawBadQuery j (T.getD a (T.getD 0 ⟨0,0,0,0⟩))
        (T.getD b (T.getD 0 ⟨0,0,0,0⟩)) → accept j a b = true) :
    (rawQueries T D).length ≤ 1180 + queryGuardBudget D accept := by
  have hA : arithmeticMasks.length = 1180 := by
    simp only [arithmeticMasks,List.length_append,List.length_map]
    decide +kernel
  unfold rawQueries queryGuardBudget
  rw [List.length_append,hA,List.length_flatMap]
  apply Nat.add_le_add_left
  apply listSumMap_le
  rintro ⟨j,s⟩ _
  rw [List.length_flatMap]
  apply listSumMap_le
  intro a _
  rw [List.length_map]
  generalize List.range D = xs
  induction xs with
  | nil => simp
  | cons b xs ih =>
    have hb := h j a b
    simp only [List.filter_cons]
    split <;> split <;> simp_all <;> omega

private theorem queryGuardBudget_eq (D : ℕ) (accept : ℕ → ℕ → ℕ → Bool) :
    queryGuardBudget D accept =
      ∑ j : Fin 3, 24 * ((List.range D).map fun a =>
        ((List.range D).filter (accept j a)).length).sum := by
  let f (j : Fin 3) :=
    ((List.range D).map fun a => ((List.range D).filter (accept j a)).length).sum
  have hp : Fintype.card Units5 = 4 := Fintype.card_congr pEquiv |>.trans (by simp)
  have hq : Fintype.card Units7 = 6 := Fintype.card_congr qEquiv |>.trans (by simp)
  unfold queryGuardBudget guardTemplates
  rw [List.map_map,Finset.sum_map_toList]
  change (∑ j : QueryPhase, f j.1) = ∑ j : Fin 3, 24*f j
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,hp,hq,nsmul_eq_mul,Nat.reduceMul,Nat.cast_ofNat]

theorem rawQueries_length_small (T : LeanWang.TileSet) {D : ℕ}
    (hD : D = 3 ∨ D = 9) : (rawQueries T D).length + 24*D ≤ 1180+72*D^2 := by
  let accept (j a b : ℕ) := decide (j ≠ 0 ∨ a ≠ b)
  have hb := rawQueries_length_of T D accept (by
    intro j a b h
    simp only [accept,decide_eq_true_eq]
    by_contra! h'
    rcases h' with ⟨rfl,rfl⟩
    exact h (by simp [rawBadQuery]))
  rw [queryGuardBudget_eq] at hb
  simp only [Fin.sum_univ_three] at hb
  rcases hD with rfl | rfl
  · exact (Nat.add_le_add_right hb _).trans (by decide +kernel)
  · exact (Nat.add_le_add_right hb _).trans (by decide +kernel)

theorem rawQueries_length_singleton (T : LeanWang.TileSet) :
    (rawQueries T 1).length ≤ 1180+48 := by
  let accept (j a b : ℕ) := decide (j ≠ 0 ∨ a ≠ b)
  have hb := rawQueries_length_of T 1 accept (by
    intro j a b h
    simp only [accept,decide_eq_true_eq]
    by_contra! h'
    rcases h' with ⟨rfl,rfl⟩
    exact h (by simp [rawBadQuery]))
  rw [queryGuardBudget_eq] at hb
  simp only [Fin.sum_univ_three] at hb
  exact hb.trans (by decide +kernel)


private theorem padding_length (n D : ℕ) : (padding n D).length = 8*(D-n) := by
  have hp : padTemplates.length = 8 := by
    simp only [padTemplates,List.length_map,Finset.length_toList,Finset.card_univ,
      Fintype.card_prod,Fintype.card_fin]
    rw [Fintype.card_congr pEquiv]
    decide
  simp [padding,List.length_flatMap,hp]
  omega

theorem rawGuardedMasks_length (T : LeanWang.TileSet) (D : ℕ) :
    (rawGuardedMasks T D).length ≤ 1180+72*D^2 := by
  rw [rawGuardedMasks,List.length_append,padding_length]
  have h := rawQueries_length T (min T.length D)
  have hl := min_le_right T.length D
  have he : D = min T.length D + (D-min T.length D) := by omega
  have hx : D^2 = (min T.length D + (D-min T.length D))^2 := congrArg (·^2) he
  have hd := Nat.le_self_pow (show 2≠0 by decide) (D-min T.length D)
  rw [add_pow_two] at hx
  omega


theorem rawGuardedMasks_length_small (T : LeanWang.TileSet) {D : ℕ}
    (hD : D = 3 ∨ D = 9) : (rawGuardedMasks T D).length + 24*D ≤ 1180+72*D^2 := by
  rw [rawGuardedMasks,List.length_append,padding_length]
  rcases le_or_gt D T.length with h | h
  · rw [min_eq_right h,Nat.sub_self,mul_zero,add_zero]
    exact rawQueries_length_small T hD
  rw [min_eq_left h.le]
  have hb := rawQueries_length T T.length
  have hl := Nat.pow_le_pow_left (show T.length ≤ D-1 by omega) 2
  rcases hD with rfl|rfl <;> norm_num at hl ⊢ <;> omega

theorem rawGuardedMasks_length_singleton (T : LeanWang.TileSet) :
    (rawGuardedMasks T 1).length ≤ 1180+48 := by
  rw [rawGuardedMasks,List.length_append,padding_length]
  rcases le_or_gt 1 T.length with h | h
  · rw [min_eq_right h,Nat.sub_self,mul_zero,add_zero]
    exact rawQueries_length_singleton T
  rw [show min T.length 1=0 by omega]
  exact (Nat.add_le_add_right (rawQueries_length T 0) _).trans (by decide)

theorem rawGuardedMasks_length_four (T : LeanWang.TileSet) (hn : T.length = 4) :
    (rawGuardedMasks T 9).length ≤ 2276 := by
  rw [rawGuardedMasks,List.length_append,padding_length,hn]
  let accept (j a b : ℕ) := decide (j ≠ 0 ∨ a ≠ b)
  have hb := rawQueries_length_of T 4 accept (by
    intro j a b h
    simp only [accept,decide_eq_true_eq]
    by_contra! h'
    rcases h' with ⟨rfl,rfl⟩
    exact h (by simp [rawBadQuery]))
  rw [queryGuardBudget_eq] at hb
  simp only [Fin.sum_univ_three] at hb
  exact (Nat.add_le_add_right hb _).trans (by decide +kernel)

theorem rawGuardedMasks_length_ten (T : LeanWang.TileSet) (hn : T.length = 10) :
    (rawGuardedMasks T 27).length ≤ 8516 := by
  rw [rawGuardedMasks,List.length_append,padding_length,hn]
  exact (Nat.add_le_add_right (rawQueries_length T 10) _).trans (by decide)

end
end TranslationTiling.FiniteCompiler.Packed.CommonEight
