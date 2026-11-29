import TranslationTiling.FiniteCompiler.Effective.RankedAxisGuardWitnesses
import TranslationTiling.FiniteCompiler.Effective.RankedAxisGuardModel
import TranslationTiling.FiniteCompiler.Effective.AxisSlotGuardMasks

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open PairSmall GuardedCompiler SharedCoordinates Effective RankedAxis
open AxisParameters (columnIndex columnIndex_bijective)
open scoped Classical
noncomputable section
local instance rankedAxisPatternRolesFrame : SeedFrame := compactSeedFrame

variable {k m w : ℕ} {T : LeanWang.TileSet} (c : Code T ((radix m w)^k))
local instance rankedAxisPatternRolesAlphabet : AlphabetFamily (system c) := GuardedCompiler.alphabet c

abbrev APart (p : PartialTest (system c)) :=
  {i : Fin 18 // arithmeticColumn i ∈ p.columns}

abbrev WPart (p : PartialTest (system c)) :=
  {g : Bool // wangColumn g ∈ p.columns}

def patternWord (p : PartialTest (system c)) (g : WPart c p) (d : Fin k) :
    RankedAxis.Word m w :=
  wangLetterEquiv c g.val (p.label ⟨wangColumn g.val,g.property⟩) d

abbrev PatternSlots (p : PartialTest (system c)) :=
  Σ g : WPart c p, Σ d : Fin k, {i : Fin m // ((patternWord c p g d).val i).val ≠ 0}

abbrev PatternSupport (p : PartialTest (system c)) := APart c p ⊕ PatternSlots c p

def patternRole (p : PartialTest (system c)) (v : WangSlot k m → Bool) :
    PatternSupport c p → GuardRole k m
  | .inl i =>
      .arithmetic (arithmeticRow i.val)
        (arithmeticLetterEquiv c i.val (p.label ⟨arithmeticColumn i.val,i.property⟩))
  | .inr ⟨g,d,i⟩ =>
      let row : WangSlot k m := (g.val,d,i.val)
      .wang row (query ((patternWord c p g d).val i.val) (v row))

theorem patternRole_injective (p : PartialTest (system c)) (v : WangSlot k m → Bool) :
    Function.Injective (fun i => (patternRole c p v i).row) := by
  rintro (i | ⟨g,d,i⟩) (j | ⟨h,e,j⟩) he
  · apply congrArg Sum.inl
    apply Subtype.ext
    have h := Sum.inl.inj he
    exact Fin.ext (congrArg (fun a : FourValueRow 0 => a.val) h)
  · cases he
  · cases he
  · have hs : (g.val,d,i.val) = ((h.val,e,j.val) : WangSlot k m) := Sum.inr.inj he
    have hg : g = h := Subtype.ext (congrArg Prod.fst hs)
    subst h
    have hd : d = e := congrArg (fun v : WangSlot k m => v.2.1) hs
    subst e
    have hi : i = j := Subtype.ext (congrArg (fun v : WangSlot k m => v.2.2) hs)
    subst j
    rfl

theorem support_nonempty (p : PartialTest (system c)) (hp : p ∈ patterns c) :
    Nonempty (PatternSupport c p) := by
  obtain ⟨i,hi,hm⟩ := patterns_has_arithmetic c p hp
  exact ⟨.inl ⟨⟨i.val,hi⟩,hm⟩⟩

def arithmeticPicker (W : WordArray (system c)) : FourValuePicker 0 where
  fixed i hi z :=
    let j : Fin 18 := ⟨i.val,hi⟩
    (show arithmeticRow j = i from Fin.ext rfl) ▸ arithmeticLetterEquiv c j (W (arithmeticColumn j) z)
  wang a _ := Fin.elim0 a

def wordPicker (W : WordArray (system c)) : Picker k m :=
  fun (g,d,i) z => (wangLetterEquiv c g (W (wangColumn g) z) d).val i

variable (s : RankedAxisParameters k m)

theorem pattern_witnesses (p : PartialTest (system c))
    (o : SharedCoordinates.Outputs s.layout) (hd : s.GuardDependencies o) (x : Plane)
    (h : ∀ i (hi : columnIndex i ∈ p.columns),
      s.letterActive c o x i (p.label ⟨columnIndex i,hi⟩)) :
    ∃ v : WangSlot k m → Bool, ∀ a : PatternSupport c p,
      ∃ u : ∀ i : RankedRow k m, SharedCoordinates.Low s.layout i,
        s.RoleWitness o (patternRole c p v a) (x,u) := by
  have ha (g : WPart c p) (d : Fin k) (i : Fin m) :
      ∃ b, queryAvailable (s.flags o (g.val,d,i) (AxisParameters.slotLine g.val x))
        (query ((patternWord c p g d).val i) b) = true :=
    (available_query _ _).mp (h (.inr g.val) g.property d i)
  choose b hb using ha
  let v (j : WangSlot k m) :=
    if hj : wangColumn j.1 ∈ p.columns then b ⟨j.1,hj⟩ j.2.1 j.2.2 else false
  refine ⟨v,?_⟩
  rintro (i | ⟨g,d,i⟩)
  · exact s.arithmetic_witness o hd _ _ x (h (.inl i.val) i.property)
  · apply s.slot_witness o hd.2.2 _ _ x
    · exact fun he => i.property ((query_omit_iff _ _).mp he)
    · change queryAvailable (s.flags o (g.val,d,i.val) (AxisParameters.slotLine g.val x))
        (query ((patternWord c p g d).val i.val) (v (g.val,d,i.val))) = true
      simpa only [v,Prod.fst,Prod.snd,dif_pos g.property] using hb g d i.val

def sudokuModel (W : WordArray (system c)) : SharedCoordinates.Outputs s.layout :=
  s.model (fourValueModel (arithmeticPicker c W)) (wordPicker c W)

theorem model_arithmetic_active (W : WordArray (system c)) (x : Plane)
    (i : Fin 18) (a : Letter (system c) (arithmeticColumn i)) :
    s.arithmeticActive (s.sudokuModel c W) x (arithmeticRow i) (arithmeticLetterEquiv c i a) ↔
      a = W (arithmeticColumn i) (lineValue (system c) (arithmeticColumn i) x) := by
  let row := arithmeticRow i
  let p := arithmeticPicker c W
  change DigitActive (fourValuePrivateAt (fourValueModel p) x row)
    (fourValueDigitSubgroup row (arithmeticLetterEquiv c i a)) ↔ _
  rw [fourValueModel_fixed_active p row i.isLt,arithmeticLine c]
  change arithmeticLetterEquiv c i a =
    arithmeticLetterEquiv c i (W (arithmeticColumn i) (lineValue (system c) (arithmeticColumn i) x)) ↔ _
  exact (arithmeticLetterEquiv c i).injective.eq_iff

theorem pattern_model_of_avoids {t : ℕ} [NeZero t] (p : PartialTest (system c))
    (e : ZMod t ≃ PatternSupport c p) (v : WangSlot k m → Bool)
    (W : WordArray (system c))
    (hW : ∀ x, ¬ p.Matches (fun i => W i (lineValue (system c) i x)))
    (hd : s.GuardDependencies (s.sudokuModel c W)) :
    Tiles (s.guardMask (s.blocksOfRoles (patternRole c p v ∘ e)))
      (Set.range (SharedCoordinates.point s.layout (s.sudokuModel c W))) := by
  let o := s.sudokuModel c W
  apply s.role_guard_of_break _ ((patternRole_injective c p v).comp e.injective) o hd
  intro x
  by_contra! hn
  have ha (a : APart c p) :
      p.label ⟨arithmeticColumn a.val,a.property⟩ =
        W (arithmeticColumn a.val) (lineValue (system c) (arithmeticColumn a.val) x.1) := by
    apply (s.model_arithmetic_active c W x.1 a.val _).mp
    by_contra he
    have hb := s.arithmetic_break o hd _ _ x he
    have h := hn (e.symm (.inl a))
    change ¬ s.RoleBreak (patternRole c p v (e (e.symm (.inl a)))) o x at h
    rw [Equiv.apply_symm_apply] at h
    exact h hb
  have hw (g : WPart c p) (d : Fin k) :
      patternWord c p g d =
        wangLetterEquiv c g.val (W (wangColumn g.val) (AxisParameters.slotLine g.val x.1)) d := by
    let q := wangLetterEquiv c g.val (W (wangColumn g.val) (AxisParameters.slotLine g.val x.1)) d
    apply (model_reads_iff _ q).mp
    intro i
    let row : WangSlot k m := (g.val,d,i)
    let state := (patternWord c p g d).val i
    by_cases h : state.val = 0
    · simp [available,h,state]
    · let a : PatternSupport c p := .inr ⟨g,d,⟨i,h⟩⟩
      have he := hn (e.symm a)
      change ¬ s.RoleBreak (patternRole c p v (e (e.symm a))) o x at he
      rw [Equiv.apply_symm_apply] at he
      have hp : queryPasses (stateAt (wordPicker c W) row x.1) (query state (v row)) = true := by
        by_contra hp
        exact he (s.slot_model_break (fourValueModel (arithmeticPicker c W)) (wordPicker c W)
          row _ x (Bool.eq_false_of_not_eq_true hp))
      exact passes_available _ _ _ hp
  apply hW x.1
  intro i
  obtain ⟨j,hj⟩ := columnIndex_bijective.2 i.val
  have hi : columnIndex j ∈ p.columns := hj.symm ▸ i.property
  let he (i : ↥p.columns) : Prop := W i.val (lineValue (system c) i.val x.1) = p.label i
  have hs : (⟨columnIndex j,hi⟩ : ↥p.columns) = i := Subtype.ext hj
  have hq : he ⟨columnIndex j,hi⟩ := by
    unfold he
    rcases j with j | g
    · exact (ha ⟨j,hi⟩).symm
    · apply (wangLetterEquiv c g).injective
      funext d
      change wangLetterEquiv c g (W (wangColumn g) (lineValue (system c) (wangColumn g) x.1)) d =
        patternWord c p ⟨g,hi⟩ d
      rw [← wangLine c]
      exact (hw ⟨g,hi⟩ d).symm
  exact cast (congrArg he hs) hq


theorem pattern_model_holds {t : ℕ} [NeZero t] (p : PartialTest (system c)) (hp : p ∈ patterns c)
    (e : ZMod t ≃ PatternSupport c p) (v : WangSlot k m → Bool)
    (W : WordArray (system c)) (hW : LineRule (system c) W)
    (hd : s.GuardDependencies (s.sudokuModel c W)) :
    Tiles (s.guardMask (s.blocksOfRoles (patternRole c p v ∘ e)))
      (Set.range (SharedCoordinates.point s.layout (s.sudokuModel c W))) :=
  s.pattern_model_of_avoids c p e v W (fun x => patterns_sound c p hp _ (hW x)) hd


end
end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
