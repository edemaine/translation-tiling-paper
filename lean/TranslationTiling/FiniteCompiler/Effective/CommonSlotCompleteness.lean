import TranslationTiling.FiniteCompiler.Effective.CommonSlotDecode
import TranslationTiling.FiniteCompiler.Effective.CommonSlotModelDependence
import TranslationTiling.FiniteCompiler.Effective.CommonSlotModelActivation

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters

open EightSmall SharedCoordinates Effective Packed
open scoped Classical
open PairSmall (Code pEquiv qEquiv)
noncomputable section

local instance slotCompletenessFrame : SeedFrame := compactSeedFrame
set_option maxRecDepth 5000

variable {k m w : ℕ} {T : LeanWang.TileSet} (c : Code T ((slotRadix m w)^k))
local instance slotCompletenessAlphabet : AlphabetFamily (system c) := EightSmall.family c

def arithmeticPicker (W : WordArray (system c)) : ArithmeticMarkers.CommonEight.Picker :=
  fun i z => ArithmeticMarkers.CommonEight.ordinaryLabel i (arithmeticLetterEquiv c i (W (arithmeticColumn i) z))

def wordPicker (W : WordArray (system c)) : SlotPicker k m :=
  fun (g,d,i) z => slotState (wangLetterEquiv c g (W (wangColumn g) z) d) i

variable (s : SlotParameters k m)

theorem slice_model (old : ArithmeticMarkers.CommonEight.Board) (pick : SlotPicker k m) (v : s.ExtraLow) :
    s.oldSlice (s.slotModel old pick) v = old :=
  rfl

theorem model_dependencies (pick₀ : ArithmeticMarkers.CommonEight.Picker) (pick : SlotPicker k m) :
    s.cycleDependencies (s.slotModel (ArithmeticMarkers.CommonEight.board pick₀) pick) := by
  let o₀ := ArithmeticMarkers.CommonEight.board pick₀
  let o := s.slotModel o₀ pick
  refine ⟨?_,?_,s.model_markerTests o₀ pick⟩
  · intro F hF
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hF
    apply (s.oldTileLift_iff _ o).mpr
    intro v
    rw [s.slice_model o₀ pick v]
    exact ArithmeticMarkers.CommonEight.board_baseline pick₀ _ hf
  · intro F hF
    obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp hF
    apply (productInvariance_iff _ _ _ o).mpr
    intro x
    change o₀.privateOutput (s.oldBase (x-lowStep s.layout (.inr j))) i =
      o₀.privateOutput (s.oldBase x) i
    have he : s.oldBase (x-lowStep s.layout (.inr j)) = s.oldBase x := by
      refine Prod.ext (by simp [oldBase,lowStep]) (funext fun a => ?_)
      simp [oldBase,lowStep]
      rfl
    rw [he]

theorem model_activations (W : WordArray (system c)) (hw : w ≤ m) :
    s.activationHolds (s.slotModel (ArithmeticMarkers.CommonEight.board (arithmeticPicker c W)) (wordPicker c W)) hw := by
  intro g d S hS
  have := shiftCount_neZero (selected_nonempty hw hS)
  change Tiles (s.mask g d S) _
  apply s.model_mask
  intro x
  exact slotState_meets hw (wangLetterEquiv c g (W (wangColumn g) (slotLine g x)) d) S hS

theorem model_letter (W : WordArray (system c)) (x : Plane)
    (u : ∀ i, SharedCoordinates.Low s.layout i)
    (i : Fin 16 ⊕ Bool) (a : Letter (system c) (columnIndex i)) :
    s.letterActiveOn c (s.slotModel (ArithmeticMarkers.CommonEight.board (arithmeticPicker c W)) (wordPicker c W)) x u i a ↔
      a = W (columnIndex i) (lineValue (system c) (columnIndex i) x) := by
  let p := arithmeticPicker c W
  let q := wordPicker c W
  rcases i with i | g
  · let b : ArithmeticMarkers.CommonEight.CycleLabel (ArithmeticMarkers.CommonEight.ordinaryRow i) :=
      arithmeticLetterEquiv c i a
    change DigitActive (ArithmeticMarkers.CommonEight.baseFrame.rowFunction
        (s.oldSlice (s.slotModel (ArithmeticMarkers.CommonEight.board p) q) 0) x (fun j => u (.inl j)) (ArithmeticMarkers.CommonEight.ordinaryRow i) b) ⊤ ↔ _
    rw [s.slice_model (ArithmeticMarkers.CommonEight.board p) q 0]
    refine (ArithmeticMarkers.CommonEight.board_label_active p i b x (fun j => u (.inl j))).trans ?_
    rw [arithmeticLine c]
    change ArithmeticMarkers.CommonEight.ordinaryLabel i (arithmeticLetterEquiv c i a) =
      ArithmeticMarkers.CommonEight.ordinaryLabel i (arithmeticLetterEquiv c i
        (W (arithmeticColumn i) (lineValue (system c) (arithmeticColumn i) x))) ↔ _
    exact ((finCongr (ArithmeticMarkers.CommonEight.arity_eq i)).symm.injective.comp
      (arithmeticLetterEquiv c i).injective).eq_iff
  · let o := ArithmeticMarkers.CommonEight.board p
    let b := W (wangColumn g) (lineValue (system c) (wangColumn g) x)
    change (∀ d, SlotWords.Reads (s.Active (s.slotModel o q) g d (slotLine g x))
      (wangLetterEquiv c g a d)) ↔ a = b
    have he (d : Fin k) (i : Fin m) (j : Fin 3) :
        s.Active (s.slotModel o q) g d (slotLine g x) i j ↔
          SlotWords.Uses (wangLetterEquiv c g b d) i j := by
      rw [s.model_marker_active o q]
      change slotState (wangLetterEquiv c g (W (wangColumn g) (slotLine g x)) d) i = some j ↔ _
      rw [wangLine c,slotState_uses]
    constructor
    · intro h
      apply (wangLetterEquiv c g).injective
      funext d
      symm
      apply (SlotWords.reads_uses_iff _ _).mp
      exact fun i => (he d i.val _).mp (h d i)
    · rintro rfl d i
      exact (he d i.val _).mpr ⟨i.property,rfl⟩

end
end TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters
