import TranslationTiling.FiniteCompiler.Effective.CommonSlotGuardMasks
import TranslationTiling.FiniteCompiler.Effective.CommonSlotCompleteness

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters

open EightSmall SharedCoordinates Effective ArithmeticMarkers.CommonVerticalSeed Packed
open scoped Classical
open PairSmall (Code pEquiv qEquiv)
noncomputable section

local instance slotGuardedDeckFrame : SeedFrame := compactSeedFrame
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

variable {k m w : ℕ} {T : LeanWang.TileSet} (c : Code T ((slotRadix m w)^k))
local instance slotGuardedDeckAlphabet : AlphabetFamily (system c) := EightSmall.family c
variable (s : SlotParameters k m)

def guardMask (p : PartialTest (system c)) (hp : p ∈ patterns c) :=
  (s.exists_guardMask c p hp).choose

theorem guardMask_spec (p : PartialTest (system c)) (hp : p ∈ patterns c) (o : SharedCoordinates.Outputs s.layout) (hd : s.cycleDependencies o) :
    Tiles (s.guardMask c p hp) (Set.range (SharedCoordinates.point s.layout o)) ↔
      ∀ x u, ¬ (∀ i (hi : columnIndex i ∈ p.columns),
        s.letterActiveOn c o x u i (p.label ⟨columnIndex i,hi⟩)) :=
  (s.exists_guardMask c p hp).choose_spec.2.2 o hd

def seedMask (g : Guard) := (s.exists_seedMask c g).choose

theorem seedMask_spec (g : Guard) (o : SharedCoordinates.Outputs s.layout) (hd : s.cycleDependencies o) :
    Tiles (s.seedMask c g) (Set.range (SharedCoordinates.point s.layout o)) ↔ s.seedCyclePasses c o g :=
  (s.exists_seedMask c g).choose_spec.2.2 o hd

def slotGuardsHold (o : SharedCoordinates.Outputs s.layout) : Prop :=
  ∀ p (hp : p ∈ patterns c),
    Tiles (s.guardMask c p hp) (Set.range (SharedCoordinates.point s.layout o))

def slotSeedsHold (o : SharedCoordinates.Outputs s.layout) : Prop :=
  ∀ g, Tiles (s.seedMask c g) (Set.range (SharedCoordinates.point s.layout o))

theorem slot_sound (hwm : w ≤ m) (o : SharedCoordinates.Outputs s.layout)
    (hd : s.cycleDependencies o) (hf : s.fallbackHolds o) (ha : s.activationHolds o hwm)
    (hs : s.slotSeedsHold c o) (hp : s.slotGuardsHold c o) : LeanWang.TilesPlane T := by
  obtain ⟨W,hW⟩ := s.decode_letters c o hwm hd hf ha
  have hh := patterns_complete c W (fun x p hpat _ hm => by
    apply (s.guardMask_spec c p hpat o hd).mp (hp p hpat) x 0
    intro i hi
    simpa only [hm ⟨columnIndex i,hi⟩] using hW x i)
  choose y hy using s.arithmetic_seed_active o hd.1
  let u := y 0
  let w := y 1 - u
  have he (t : Fin 2) : w*t.val+u = y t := by fin_cases t <;> simp [w,u]
  have hr {r : ℕ} (V : Sudoku.EightArithmetic.Column r → ℤ → (ZMod r)ˣ) :
      Sudoku.EightArithmetic.arithmeticReparametrize V w 0 u = fun i m => V i (w*m+u) := by
    funext i m
    simp [Sudoku.EightArithmetic.arithmeticReparametrize]
  have hp6 := Sudoku.EightArithmetic.sixth_lines hh.1
  have hq6 := Sudoku.EightArithmetic.sixth_lines hh.2.1
  have hp' := Sudoku.EightArithmetic.sixth_arithmetic hh.1
  have hq' := Sudoku.EightArithmetic.sixth_arithmetic hh.2.1
  apply Sudoku.EightArithmetic.projected_query_soundness T _
    (Sudoku.EightArithmetic.restrict_rule (Sudoku.EightArithmetic.sixth_rule hh.2.2) u w)
  · simpa only [hr,Sudoku.EightArithmetic.restrictRows,Sudoku.EightArithmetic.sixth] using
      Sudoku.EightArithmetic.arithmeticReparametrize_lineRule hp' w 0 u
  · simpa only [hr,Sudoku.EightArithmetic.restrictRows,Sudoku.EightArithmetic.sixth] using
      Sudoku.EightArithmetic.arithmeticReparametrize_lineRule hq' w 0 u
  · simpa only [hr,Sudoku.EightArithmetic.restrictRows,Sudoku.EightArithmetic.sixth] using
      Sudoku.EightArithmetic.reparametrize_sixth_lines hp6 w 0 u
  · simpa only [hr,Sudoku.EightArithmetic.restrictRows,Sudoku.EightArithmetic.sixth] using
      Sudoku.EightArithmetic.reparametrize_sixth_lines hq6 w 0 u
  apply seeds_of_templates c W u w
  intro t g ht hm
  rw [he] at hm
  let x : Plane := (0,6*y t)
  have hx := hy t
  obtain ⟨j,hj⟩ := (s.seedMask_spec c g o hd).mp (hs g) x 0
  cases j with
  | none =>
    apply hj
    change s.labelActive o x (.inl (ArithmeticMarkers.CommonEight.seedRow (seedTag g))) (seedLabel (seedTag g))
    rw [ht]
    exact (s.seedLabel_active o t x).mpr hx
  | some j =>
    apply hj
    change s.letterActive c o x (.inl (seedColumn g j)) (seedLetter c g j)
    rw [((seed_matches_word c W x g).mp hm) j]
    exact hW x _

theorem slot_complete (hwm : w ≤ m) (h : LeanWang.TilesPlane T) :
    ∃ o : SharedCoordinates.Outputs s.layout,
      s.cycleDependencies o ∧ s.fallbackHolds o ∧ s.activationHolds o hwm ∧
        s.slotSeedsHold c o ∧ s.slotGuardsHold c o := by
  obtain ⟨W,hW,hseed⟩ := wordArray_of_wang c h
  let p := arithmeticPicker c W
  let q := wordPicker c W
  let o := s.slotModel (ArithmeticMarkers.CommonEight.board p) q
  have hd := s.model_dependencies p q
  refine ⟨o,hd,s.model_fallbackTests (ArithmeticMarkers.CommonEight.board p) q,s.model_activations c W hwm,?_,?_⟩
  · intro g
    apply (s.seedMask_spec c g o hd).mpr
    intro x u
    by_contra! hall
    have ha := hall none
    change DigitActive (ArithmeticMarkers.CommonEight.baseFrame.rowFunction (s.oldSlice o 0) x
      (fun i => u (.inl i)) (ArithmeticMarkers.CommonEight.seedRow (seedTag g)) (seedLabel (seedTag g))) ⊤ at ha
    rw [s.slice_model] at ha
    apply hseed g x ((ArithmeticMarkers.CommonEight.board_seed_active p _ x _).mp ha)
    apply (seed_matches_word c W x g).mpr
    intro j
    exact (s.model_letter c W x u (.inl (seedColumn g j)) _).mp (hall (some j))
  · intro b hb
    apply (s.guardMask_spec c b hb o hd).mpr
    intro x u hx
    apply patterns_sound c b hb _ (hW x)
    intro i
    obtain ⟨j,hj⟩ := columnIndex_bijective.2 i.val
    have hi : columnIndex j ∈ b.columns := hj.symm ▸ i.property
    have he := ((s.model_letter c W x u j _).mp (hx j hi)).symm
    have hsub : (⟨columnIndex j,hi⟩ : ↥b.columns) = i := Subtype.ext hj
    change W i.val (lineValue (system c) i.val x) = b.label i
    exact (congrArg (fun u : ↥b.columns =>
      W u.val (lineValue (system c) u.val x) = b.label u) hsub) ▸ he

end
end TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters
