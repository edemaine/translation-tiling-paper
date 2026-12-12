import TranslationTiling.FiniteCompiler.Effective.CommonSlotWordBridge
import TranslationTiling.FiniteCompiler.Effective.CommonSlotPatternCycle

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters

open EightSmall SharedCoordinates Effective Packed
open scoped Classical
open PairSmall (Code pEquiv qEquiv)
noncomputable section

local instance slotWordCoordinatesFrame : SeedFrame := compactSeedFrame

private def columnEquiv : Fin 16 ⊕ Bool ≃ Fin 18 :=
  ((Equiv.refl (Fin 16)).sumCongr finTwoEquiv.symm).trans finSumFinEquiv

def columnIndex : Fin 16 ⊕ Bool → Fin 18 :=
  Sum.elim arithmeticColumn wangColumn

theorem columnIndex_bijective : Function.Bijective columnIndex := by
  have he : columnIndex = columnEquiv := by
    funext x
    rcases x with i | g
    · rfl
    · cases g <;> decide +kernel
  rw [he]
  exact columnEquiv.bijective

variable {k m w : ℕ} {T : LeanWang.TileSet} (c : Code T ((slotRadix m w)^k))
local instance slotWordCoordinatesAlphabet : AlphabetFamily (system c) := EightSmall.family c

def arithmeticLetterEquiv (i : Fin 16) :
    Letter (system c) (arithmeticColumn i) ≃ ArithmeticMarkers.CommonEight.CycleLabel (arithmeticRow i) :=
  finCongr (arithmetic_arity _ i).symm

private theorem wangArity (g : Bool) : EightSmall.arity ((slotRadix m w)^k) (wangColumn g) =
    (slotRadix m w)^k := by
  cases g <;> rfl

def wangLetterEquiv (g : Bool) :
    Letter (system c) (wangColumn g) ≃ (Fin k → SlotWords.Word m w 3) :=
  (finCongr (wangArity (k := k) (m := m) (w := w) g)).trans (slotWordEquiv k m w)

theorem arithmeticLine (i : Fin 16) (x : Plane) :
    ArithmeticMarkers.CommonEight.line i x = lineValue (system c) (arithmeticColumn i) x := by
  simp only [ArithmeticMarkers.CommonEight.line,lineValue,arithmetic_slope]

theorem wangLine (g : Bool) (x : Plane) :
    slotLine g x = lineValue (system c) (wangColumn g) x := by
  simp only [slotLine,lineValue,wang_slope,slopeNumber]

variable (s : SlotParameters k m)

theorem arithmetic_active_on_line (o : SharedCoordinates.Outputs s.layout)
    (hd : s.cycleDependencies o) (i : Fin 16) (x : Plane) (a : ArithmeticMarkers.CommonEight.CycleLabel (arithmeticRow i)) :
    s.labelActive o x (.inl (arithmeticRow i)) a ↔
      s.labelActive o (0,lineValue (system c) (arithmeticColumn i) x) (.inl (arithmeticRow i)) a := by
  have he : s.rowFunction o x (.inl (arithmeticRow i)) a =
      s.rowFunction o (0,lineValue (system c) (arithmeticColumn i) x) (.inl (arithmeticRow i)) a := by
    refine ArithmeticMarkers.CommonEight.baseFrame.rowFunction_line (s.arithmetic_dependence o hd.1 0) i a x _ ?_ 0
    rw [arithmeticLine c]
    simp [ArithmeticMarkers.CommonEight.line]
  unfold labelActive
  rw [he]

def seedLabel (t : Fin 2) : ArithmeticMarkers.CommonEight.CycleLabel (ArithmeticMarkers.CommonEight.seedRow t) :=
  ⟨0,(by decide +kernel : ∀ j : Fin 2, 0<ArithmeticMarkers.CommonEight.cycleArity
    (ArithmeticMarkers.CommonEight.seedRow j)) t⟩

theorem seedLabel_active (o : SharedCoordinates.Outputs s.layout) (t : Fin 2) (x : Plane) :
    s.labelActive o x (.inl (ArithmeticMarkers.CommonEight.seedRow t)) (seedLabel t) ↔
      DigitActive (ArithmeticMarkers.CommonEight.baseFrame.rowFunction (s.oldSlice o 0) x 0
        (ArithmeticMarkers.CommonEight.seedRow t) (seedLabel t)) ⊤ :=
  Iff.rfl

/-- Reading a letter means that each of its selected rows is active. -/
def letterActiveOn (o : SharedCoordinates.Outputs s.layout) (x : Plane)
    (u : ∀ i, SharedCoordinates.Low s.layout i) :
    (i : Fin 16 ⊕ Bool) → Letter (system c) (columnIndex i) → Prop
  | .inl i, a => s.labelActiveOn o x u (.inl (arithmeticRow i)) (arithmeticLetterEquiv c i a)
  | .inr g, a => ∀ d, SlotWords.Reads (s.Active o g d (slotLine g x)) (wangLetterEquiv c g a d)

abbrev letterActive (o : SharedCoordinates.Outputs s.layout) (x : Plane) := s.letterActiveOn c o x 0

end
end TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters
