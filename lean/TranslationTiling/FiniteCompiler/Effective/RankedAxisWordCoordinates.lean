import TranslationTiling.FiniteCompiler.Effective.RankedAxisActivationSound
import TranslationTiling.FiniteCompiler.Effective.RankedAxisFrame
import TranslationTiling.FiniteCompiler.Effective.RankedAxisWords
import TranslationTiling.FiniteCompiler.Effective.AxisSlotWordCoordinates

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open PairSmall GuardedCompiler SharedCoordinates Effective
open AxisParameters (columnIndex columnIndex_bijective slotLine)
open scoped Classical
noncomputable section

local instance rankedAxisWordCoordinatesFrame : SeedFrame := compactSeedFrame

variable {k m w : ℕ} {T : LeanWang.TileSet} (c : Code T ((RankedAxis.radix m w)^k))
local instance rankedAxisWordCoordinatesAlphabet : AlphabetFamily (system c) := GuardedCompiler.alphabet c

def arithmeticLetterEquiv (i : Fin 18) :
    Letter (system c) (arithmeticColumn i) ≃ FourValueLabel (arithmeticRow i) :=
  finCongr (arithmetic_arity _ i).symm

private theorem wangArity (g : Bool) : PairSmall.arity ((RankedAxis.radix m w)^k) (wangColumn g) =
    (RankedAxis.radix m w)^k := by
  cases g <;> rfl

def wangLetterEquiv (g : Bool) :
    Letter (system c) (wangColumn g) ≃ (Fin k → RankedAxis.Word m w) :=
  (finCongr (wangArity (k := k) (m := m) (w := w) g)).trans (RankedAxis.codeWord k m w)

theorem arithmeticLine (i : Fin 18) (x : Plane) :
    fourValueLineValue (arithmeticRow i) x = lineValue (system c) (arithmeticColumn i) x := by
  simp only [fourValueLineValue,lineValue,arithmetic_slope]

theorem wangLine (g : Bool) (x : Plane) :
    slotLine g x = lineValue (system c) (wangColumn g) x := by
  simp only [slotLine,lineValue,wang_slope,AxisParameters.slopeNumber]

variable (s : RankedAxisParameters k m)

def ArithmeticHolds (o : SharedCoordinates.Outputs s.layout) :=
  ∀ F ∈ s.arithmeticTiles, Tiles F (Set.range (SharedCoordinates.point s.layout o))

def arithmeticActive (o : SharedCoordinates.Outputs s.layout) (x : Plane) (i : FourValueRow 0)
    (a : FourValueLabel i) :=
  DigitActive (fourValuePrivateAt (s.oldSlice o 0) x i) (fourValueDigitSubgroup i a)

def letterActive (o : SharedCoordinates.Outputs s.layout) (x : Plane) :
    (i : Fin 18 ⊕ Bool) → Letter (system c) (columnIndex i) → Prop
  | .inl i, a => s.arithmeticActive o x (arithmeticRow i) (arithmeticLetterEquiv c i a)
  | .inr g, a => ∀ d, RankedAxis.Reads (fun i => s.flags o (g,d,i) (slotLine g x))
      (wangLetterEquiv c g a d)

theorem arithmetic_active_on_line (o : SharedCoordinates.Outputs s.layout) (hd : s.ArithmeticHolds o)
    (i : Fin 18) (x : Plane) (a : FourValueLabel (arithmeticRow i)) :
    s.arithmeticActive o x (arithmeticRow i) a ↔
      s.arithmeticActive o (0,lineValue (system c) (arithmeticColumn i) x) (arithmeticRow i) a := by
  have he : fourValuePrivateAt (s.oldSlice o 0) x (arithmeticRow i) =
      fourValuePrivateAt (s.oldSlice o 0) (0,lineValue (system c) (arithmeticColumn i) x)
        (arithmeticRow i) := by
    funext u
    apply (s.arithmetic_dependence o hd 0).privateAt_line
    · change i.val < (fourValueRows 0).length-2
      rw [fourValueRows_length]
      exact i.isLt
    · rw [← arithmeticLine c]
      simp [fourValueLineValue]
  unfold arithmeticActive
  rw [he]

theorem count_neZero {v : Fin m → RankedAxis.Cap} (hv : RankedAxis.capWeight v < w)
    (hw : w ≤ 3*m) : NeZero (count v) := by
  have hi : ∃ i, (v i).val < 4 := by
    by_contra! h
    have hsum : RankedAxis.capWeight v = 3*m := by
      unfold RankedAxis.capWeight
      calc
        ∑ i, RankedAxis.capRank (v i) = ∑ _ : Fin m, 3 := by
          apply Finset.sum_congr rfl
          intro i _
          have hv : (v i).val = 4 := Nat.le_antisymm (Nat.le_of_lt_succ (v i).isLt) (h i)
          simp [RankedAxis.capRank,hv]
        _ = 3*m := by simp [Nat.mul_comm]
    omega
  obtain ⟨i,hi⟩ := hi
  have ho : observes v (i,.inl false) = true := by simp [observes,RankedAxis.selects,hi]
  have he := (observationEquiv v).symm ⟨(i,.inl false),ho⟩
  exact ⟨(Finset.card_pos.mpr ⟨he.val,he.property⟩).ne'⟩

def activationTest (g : Bool) (d : Fin k) (v : Fin m → RankedAxis.Cap)
    (hv : RankedAxis.capWeight v < w) (hw : w ≤ 3*m) :
    Finset (SharedCoordinates.Ambient s.layout) :=
  let _ := count_neZero hv hw
  s.mask g d v

def ActivationHolds (o : SharedCoordinates.Outputs s.layout) (hw : w ≤ 3*m) : Prop :=
  ∀ g d v (hv : RankedAxis.capWeight v < w),
    Tiles (s.activationTest g d v hv hw) (Set.range (SharedCoordinates.point s.layout o))

theorem decode_letters (o : SharedCoordinates.Outputs s.layout) (hw : w ≤ 3*m)
    (hA : s.ArithmeticHolds o) (hD : s.MarkerDepends o) (hF : s.FallbackDepends o)
    (hR : s.ActivationHolds o hw) :
    ∃ W : WordArray (system c), ∀ x i,
      s.letterActive c o x i (W (columnIndex i) (lineValue (system c) (columnIndex i) x)) := by
  have word (g : Bool) (d : Fin k) (z : ℤ) :
      ∃ a : RankedAxis.Word m w, RankedAxis.Reads (fun i => s.flags o (g,d,i) z) a := by
    apply RankedAxis.exists_reads
    intro v hv
    have := count_neZero hv hw
    have hr := s.mask_forces_hit g d v o hD hF (hR g d v hv) ((0,z),0)
    simpa [slotLine] using hr
  have hex (n : Fin 20) (z : ℤ) : ∃ a : Letter (system c) n,
      ∀ i, ∀ hi : columnIndex i = n, s.letterActive c o (0,z) i (hi.symm ▸ a) := by
    obtain ⟨i,rfl⟩ := columnIndex_bijective.2 n
    have hh : ∃ a, s.letterActive c o (0,z) i a := by
      rcases i with i | g
      · obtain ⟨a,ha⟩ := s.arithmetic_active o hA (arithmeticRow i) i.isLt (0,z)
        refine ⟨(arithmeticLetterEquiv c i).symm a,?_⟩
        change s.arithmeticActive o (0,z) (arithmeticRow i)
          (arithmeticLetterEquiv c i ((arithmeticLetterEquiv c i).symm a))
        rw [Equiv.apply_symm_apply]
        exact ha
      · choose a ha using fun d => word g d z
        refine ⟨(wangLetterEquiv c g).symm a,?_⟩
        intro d
        rw [Equiv.apply_symm_apply]
        simpa [slotLine] using ha d
    obtain ⟨a,ha⟩ := hh
    refine ⟨a,fun j hj => ?_⟩
    obtain rfl := columnIndex_bijective.1 hj
    exact ha
  choose W hW using hex
  refine ⟨W,?_⟩
  intro x i
  have hl := hW (columnIndex i) (lineValue (system c) (columnIndex i) x) i rfl
  rcases i with i | g
  · exact (s.arithmetic_active_on_line c o hA i x _).mpr hl
  · change ∀ d, RankedAxis.Reads (fun i => s.flags o (g,d,i) (slotLine g x))
      (wangLetterEquiv c g (W (wangColumn g) (lineValue (system c) (wangColumn g) x)) d)
    rw [wangLine c]
    change ∀ d, RankedAxis.Reads
      (fun i => s.flags o (g,d,i) (slotLine g (0,lineValue (system c) (wangColumn g) x)))
      (wangLetterEquiv c g (W (wangColumn g) (lineValue (system c) (wangColumn g) x)) d) at hl
    simpa [slotLine] using hl

end
end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
