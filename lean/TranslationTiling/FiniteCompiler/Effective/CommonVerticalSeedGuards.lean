import TranslationTiling.FiniteCompiler.Effective.CommonVerticalSeedModel
import TranslationTiling.FiniteCompiler.GuardedSeeds
import TranslationTiling.FiniteCompiler.EightSmallSystem
import TranslationTiling.SudokuArithmetic.EightInterceptSeeds

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonVerticalSeed

open Sudoku.EightArithmetic
open Sudoku.EightPatch (allowed Seeds)
noncomputable section
set_option maxHeartbeats 2000000
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Each seed rules out the homogeneous triples and the unwanted letters
in column zero. A letter allowed at the indicated seed is tested at the other
seed, where it is forbidden. This gives a uniform list with duplicates. -/
abbrev Template (r : ℕ) := Bool × (ZMod r)ˣ × Fin 2

abbrev seedDigit (r : ℕ) (t : Fin 2) (v : ZMod r) := v.val ∈ allowed r t.val

def tag (r : ℕ) (h : Template r) : Fin 2 :=
  if h.1 then h.2.2 else
    if h.2.1.val.val ∈ allowed r h.2.2.val then 1-h.2.2 else h.2.2

def templateMatches (r : ℕ) (V : Sudoku.EightArithmetic.Column r → ℤ → (ZMod r)ˣ) (x : Plane) (h : Template r) : Prop :=
  if h.1 then ∀ j : Fin 3, let n := InterceptSeeds.sample r j
    (V (atColumn r n) (x.1*(n:ℤ)+x.2)).val = h.2.1.val*(n:ZMod r)
  else V (atColumn r 0) x.2 = h.2.1

def passes (r : ℕ) (V : Sudoku.EightArithmetic.Column r → ℤ → (ZMod r)ˣ) (t : Fin 2) (x : Plane) : Prop :=
  ∀ h : Template r, tag r h = t → ¬ templateMatches r V x h

theorem template_count : Fintype.card (Template 5 ⊕ Template 7) = 40 := by decide +kernel

private theorem tag_forbidden {r : ℕ} (hr : r=5 ∨ r=7) (v : (ZMod r)ˣ) (t : Fin 2) :
    v.val.val ∉ allowed r (tag r (false,v,t)).val := by
  have h : ∀ v : (ZMod r)ˣ, ∀ t : Fin 2,
      v.val.val ∉ allowed r (tag r (false,v,t)).val := by
    rcases hr with rfl|rfl <;> decide +kernel
  exact h v t

private theorem sample_at (r : ℕ) (j : Fin 3) :
    atColumn r (InterceptSeeds.sample r j) = ⟨j.val+1,by omega⟩ := by
  by_cases hr : r=5 <;> fin_cases j <;> simp [atColumn,InterceptSeeds.sample,Sudoku.EightPatch.position,hr] <;> rfl

private theorem seed_of_passes {r : ℕ} [Fact r.Prime]
    (V : Sudoku.EightArithmetic.Column r → ℤ → (ZMod r)ˣ) (t : Fin 2) (y : ℤ)
    (hp : passes r V t (0,y)) :
    (V 0 y).val.val ∈ allowed r t.val ∧ ∀ a : ZMod r, a≠0 → ∃ j : Fin 3,
      (V ⟨j.val+1,by omega⟩ y).val ≠ a*(Sudoku.EightPatch.position r (j.val+1):ZMod r) := by
  constructor
  · by_contra h
    have hz : atColumn r 0 = 0 := by unfold atColumn; split <;> rfl
    apply hp (false,V 0 y,t) (by simp [tag,h])
    simp [templateMatches,hz]
  · intro a ha
    by_contra! hall
    apply hp (true,Units.mk0 a ha,t) rfl
    change ∀ j : Fin 3, _
    intro j
    simp only [sample_at,zero_mul,zero_add]
    exact hall j

private theorem phase_test (t : Fin 2) (y : ZMod 35) (h : active t y) :
    let yp := (ZMod.castHom (by decide : 5 ∣ 35) (ZMod 5)) y
    let yq := (ZMod.castHom (by decide : 7 ∣ 35) (ZMod 7)) y
    yp ≠ 0 ∧ yq ≠ 0 ∧ seedDigit 5 t yp ∧ seedDigit 7 t yq := by
  obtain ⟨s,rfl⟩ := labels.symm.surjective y
  change active t (height s) at h
  simp only [active,labels_height] at h
  fin_cases t <;> rcases s with z | (z | z) <;> first | contradiction | skip
  · exact (by decide +kernel : ∀ z : ZMod 3, let y := height (.inl z)
           let yp := (ZMod.castHom (by decide : 5 ∣ 35) (ZMod 5)) y
           let yq := (ZMod.castHom (by decide : 7 ∣ 35) (ZMod 7)) y
           yp ≠ 0 ∧ yq ≠ 0 ∧ seedDigit 5 0 yp ∧ seedDigit 7 0 yq) z
  · exact (by decide +kernel : ∀ z : Fin 1 × ZMod 2, let y := height (.inr (.inl z))
           let yp := (ZMod.castHom (by decide : 5 ∣ 35) (ZMod 5)) y
           let yq := (ZMod.castHom (by decide : 7 ∣ 35) (ZMod 7)) y
           yp ≠ 0 ∧ yq ≠ 0 ∧ seedDigit 5 1 yp ∧ seedDigit 7 1 yq) z

theorem canonical_passes {r : ℕ} [NeZero r] (hr : r=5 ∨ r=7) (hp : r.Prime)
    (t : Fin 2) (x : Plane) (hx : active t (x.2 : ZMod 35)) :
    passes r (fun _ m => Sudoku.lastDigit r hp m) t x := by
  letI : Fact r.Prime := ⟨hp⟩
  have h := phase_test t (x.2:ZMod 35) hx
  simp only [map_intCast] at h
  have hne : (x.2 : ZMod r) ≠ 0 := by rcases hr with rfl|rfl <;> tauto
  have hd : seedDigit r t (x.2 : ZMod r) := by rcases hr with rfl|rfl <;> tauto
  intro h ht
  rcases h with ⟨b,v,u⟩
  cases b
  · intro hm
    change Sudoku.lastDigit r hp x.2 = v at hm
    have he : v.val = (x.2 : ZMod r) := hm ▸ Sudoku.lastDigit_eq_of_not_dvd r hp
      (fun h => hne ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h))
    rw [← he] at hd
    have hv := tag_forbidden hr v u
    rw [ht] at hv
    exact hv hd
  · obtain ⟨j,hj⟩ := InterceptSeeds.canonical_triples hr hp x.1 x.2 hne v.val v.ne_zero
    exact fun h => hj (h j)

/-- List the required arithmetic letters on the chosen board, in increasing slope order. -/
def size {r : ℕ} (h : Template r) := if h.1 then 3 else 1

def sample {r : ℕ} (h : Template r) (i : Fin (size h)) : ℕ :=
  if b : h.1 then InterceptSeeds.sample r ⟨i.val,by simpa [size,b] using i.isLt⟩ else 0

def letter {r : ℕ} [Fact r.Prime] (hr : r=5 ∨ r=7) (h : Template r)
    (j : Fin (size h)) : (ZMod r)ˣ :=
  if hh : h.1 then Units.mk0 (h.2.1.val*(sample h j : ZMod r)) (by
    apply mul_ne_zero h.2.1.ne_zero
    rw [sample,dif_pos hh]
    exact InterceptSeeds.sample_nonzero hr _)
  else h.2.1

theorem matches_iff {r : ℕ} [Fact r.Prime] (hr : r=5 ∨ r=7)
    (V : Sudoku.EightArithmetic.Column r → ℤ → (ZMod r)ˣ) (x : Plane) (h : Template r) :
    templateMatches r V x h ↔ ∀ j : Fin (size h), let n := sample h j
      V (atColumn r n) (x.1*(n:ℤ)+x.2) = letter hr h j := by
  rcases h with ⟨b,u⟩
  cases b
  · simp [templateMatches,sample,letter,size]
  · simp only [templateMatches,if_true]
    change (∀ j : Fin 3, _) ↔ (∀ j : Fin 3, _)
    apply forall_congr'
    intro j
    exact ⟨fun h => Units.ext h,fun h => congrArg Units.val h⟩

abbrev Guard := Template 5 ⊕ Template 7

def seedTag : Guard → Fin 2
  | .inl h => tag 5 h
  | .inr h => tag 7 h

def sampleIndex {r : ℕ} (h : Template r) (i : Fin (size h)) : ℕ :=
  if h.1 then i.val+1 else 0

theorem sampleIndex_lt {r : ℕ} (h : Template r) (j : Fin (size h)) : sampleIndex h j < 4 := by
  have hj := j.isLt
  rcases h with ⟨b,u⟩
  cases b <;> simp [size,sampleIndex] at hj ⊢ <;> omega

private theorem sampleIndex_at {r : ℕ} (h : Template r) (j : Fin (size h)) :
    (atColumn r (sample h j)).val = sampleIndex h j := by
  obtain ⟨b,u⟩ := h
  by_cases hr : r=5 <;> cases b <;> fin_cases j <;> simp [position,sample,sampleIndex,atColumn,InterceptSeeds.sample,Sudoku.EightPatch.position,hr] <;> rfl

private theorem sample_position {r : ℕ} (h : Template r) (j : Fin (size h)) :
    position r (atColumn r (sample h j)) = sample h j := by
  obtain ⟨b,u⟩ := h
  by_cases hr : r=5 <;> cases b <;> fin_cases j <;> simp [position,sample,sampleIndex,atColumn,InterceptSeeds.sample,Sudoku.EightPatch.position,hr] <;> rfl

def assignments : Guard → List (ℕ × ℕ)
  | .inl h => (List.finRange (size h)).map fun j =>
      (sampleIndex h j,(PairSmall.pEquiv (letter (Or.inl rfl) h j)).val)
  | .inr h => (List.finRange (size h)).map fun j =>
      (6+sampleIndex h j,(PairSmall.qEquiv (letter (Or.inr rfl) h j)).val)

theorem assignment_rows (g : Guard) :
    (assignments g).map Prod.fst =
      match g with
      | .inl h => if h.1 then [1,2,3] else [0]
      | .inr h => if h.1 then [7,8,9] else [6] := by
  cases g with
  | inl h => rcases h with ⟨b,u⟩; cases b <;> rfl
  | inr h => rcases h with ⟨b,u⟩; cases b <;> rfl

theorem assignment_rows_nodup (g : Guard) : ((assignments g).map Prod.fst).Nodup := by
  rw [assignment_rows]
  cases g with
  | inl h => rcases h with ⟨b,u⟩; cases b <;> simp <;> decide
  | inr h => rcases h with ⟨b,u⟩; cases b <;> simp <;> decide

theorem assignments_bound (g : Guard) (p : ℕ × ℕ) (hp : p ∈ assignments g) :
    p.1 < 12 ∧ p.2 < (if p.1 < 6 then 4 else 6) := by
  cases g with
  | inl h =>
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    have hn := sampleIndex_lt h j
    change sampleIndex h j < 12 ∧ _ < (if sampleIndex h j < 6 then 4 else 6)
    rw [if_pos (show sampleIndex h j < 6 by omega)]
    exact ⟨by omega,Fin.isLt _⟩
  | inr h =>
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    have hn := sampleIndex_lt h j
    change 6+sampleIndex h j < 12 ∧ _ < (if 6+sampleIndex h j < 6 then 4 else 6)
    rw [if_neg (show ¬6+sampleIndex h j < 6 by omega)]
    exact ⟨by omega,Fin.isLt _⟩

def templates : List (Fin 2 × List (ℕ × ℕ)) :=
  (Finset.univ : Finset Guard).toList.map fun h => (seedTag h,assignments h)

@[simp] theorem templates_length : templates.length = 40 := by
  simpa only [templates,List.length_map,Finset.length_toList,Finset.card_univ] using template_count

theorem mem_templates (p : Fin 2 × List (ℕ × ℕ)) : p ∈ templates ↔
    ∃ h : Guard, (seedTag h,assignments h) = p := by simp [templates]

section Board
open EightSmall
open PairSmall (Code pEquiv qEquiv)
local instance : SeedFrame := compactSeedFrame
variable {T : LeanWang.TileSet} {d : ℕ} (c : Code T d)
local instance : AlphabetFamily (system c) := EightSmall.family c

def digitAt (W : WordArray (system c)) (x : Plane) (i : ℕ) : ℕ :=
  if hi : i < 14 then (W ⟨i,hi⟩ (lineValue (system c) ⟨i,hi⟩ x)).val else 0

theorem assignment_matches (W : WordArray (system c)) (x : Plane) (g : Guard) :
    (∀ p ∈ assignments g, digitAt c W x p.1 = p.2) ↔
    match g with
    | .inl h => templateMatches 5 (projectedBoard c W).p x h
    | .inr h => templateMatches 7 (projectedBoard c W).q x h := by
  cases g with
  | inl h =>
    change _ ↔ templateMatches 5 (projectedBoard c W).p x h
    rw [matches_iff (Or.inl rfl)]
    simp only [assignments,List.mem_map,List.mem_finRange,true_and,forall_exists_index,
      forall_apply_eq_imp_iff]
    apply forall_congr'; intro j
    let n := sample h j
    have hn := sampleIndex_lt h j
    have hn16 : sampleIndex h j < 14 := by omega
    have hat : (⟨sampleIndex h j,hn16⟩ : Fin 14) = atP (atColumn 5 n) := by
      apply Fin.ext
      exact (sampleIndex_at h j).symm
    have hp' : position 5 (atColumn 5 n) = n := sample_position h j
    have hs : lineValue (system c) (atP (atColumn 5 n)) x = x.1*(n:ℤ)+x.2 := by
      simp [lineValue,slope,atP,system,hp',mul_comm,add_comm]
    change digitAt c W x (sampleIndex h j) = _ ↔ _
    rw [digitAt,dite_eq_left hn16,hat,hs]
    change (W _ _).val = _ ↔ pEquiv.symm _ = _
    exact ⟨fun he => pEquiv.symm_apply_eq.mpr (Fin.ext he),
      fun he => congrArg Fin.val (pEquiv.symm_apply_eq.mp he)⟩
  | inr h =>
    change _ ↔ templateMatches 7 (projectedBoard c W).q x h
    rw [matches_iff (Or.inr rfl)]
    simp only [assignments,List.mem_map,List.mem_finRange,true_and,forall_exists_index,
      forall_apply_eq_imp_iff]
    apply forall_congr'; intro j
    let n := sample h j
    have hn := sampleIndex_lt h j
    have hn16 : 6+sampleIndex h j < 14 := by omega
    have hat : (⟨6+sampleIndex h j,hn16⟩ : Fin 14) = atQ (atColumn 7 n) := by
      apply Fin.ext
      change 6+sampleIndex h j=6+(atColumn 7 n).val
      rw [sampleIndex_at]
    have hp' : position 7 (atColumn 7 n) = n := sample_position h j
    have hs : lineValue (system c) (atQ (atColumn 7 n)) x = x.1*(n:ℤ)+x.2 := by
      simp [lineValue,slope,atQ,system,hp',mul_comm,add_comm]
    change digitAt c W x (6+sampleIndex h j) = _ ↔ _
    rw [digitAt,dite_eq_left hn16,hat,hs]
    change (W _ _).val = _ ↔ qEquiv.symm _ = _
    exact ⟨fun he => qEquiv.symm_apply_eq.mpr (Fin.ext he),
      fun he => congrArg Fin.val (qEquiv.symm_apply_eq.mp he)⟩

theorem seeds_of_templates (W : WordArray (system c)) (u w : ℤ)
    (h : ∀ t : Fin 2, ∀ g : Guard, seedTag g = t →
      ¬ (∀ p ∈ assignments g, digitAt c W (0,6*(w*t.val+u)) p.1 = p.2)) :
    let V := restrictRows (sixth (projectedBoard c W)) u w
    Seeds V.p ∧ Seeds V.q := by
  constructor
  · intro t
    apply seed_of_passes (projectedBoard c W).p t (6*(w*t.val+u))
    exact fun g ht hm => h t (.inl g) ht ((assignment_matches c W _ (.inl g)).mpr hm)
  · intro t
    apply seed_of_passes (projectedBoard c W).q t (6*(w*t.val+u))
    exact fun g ht hm => h t (.inr g) ht ((assignment_matches c W _ (.inr g)).mpr hm)

theorem wordArray_of_wang (hT : LeanWang.TilesPlane T) :
    ∃ W : WordArray (system c), LineRule (system c) W ∧
      ∀ g x, active (seedTag g) (x.2 : ZMod 35) →
        ¬ (∀ p ∈ assignments g, digitAt c W x p.1 = p.2) := by
  obtain ⟨τ,hτ⟩ := (wang_plane_iff_quadrant T).mp hT
  let U := Sudoku.canonical τ (τ (0,0))
  let W := encodeArray c U
  refine ⟨W,encodeArray_lineRule c U (Sudoku.canonical_lineRule τ hτ (τ (0,0))),?_⟩
  intro g x hx hmatch
  have hm := (assignment_matches c W x g).mp hmatch
  cases g with
  | inl h =>
    have hb : (projectedBoard c W).p = fun _ m => Sudoku.lastDigit 5 (by decide) m := by
      funext j m
      exact readP_encoded c W (fun i => U i m) j m (by simp [W,encodeArray,encodeWord,atP])
    rw [hb] at hm
    exact canonical_passes (Or.inl rfl) (by decide) _ x hx h rfl hm
  | inr h =>
    have hb : (projectedBoard c W).q = fun _ m => Sudoku.lastDigit 7 (by decide) m := by
      funext j m
      exact readQ_encoded c W (fun i => U i m) j m (by simp [W,encodeArray,encodeWord,atQ])
    rw [hb] at hm
    exact canonical_passes (Or.inr rfl) (by decide) _ x hx h rfl hm

end Board
end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonVerticalSeed
