import TranslationTiling.FiniteCompiler.Effective.AxisSlotPrimes
import TranslationTiling.FiniteCompiler.Effective.RankedAxisStates

namespace TranslationTiling.FiniteCompiler.Packed

open SharedCoordinates
open scoped BigOperators

abbrev RankedRow (k m : ℕ) :=
  FourValueRow 0 ⊕ ((WangSlot k m × Bool) ⊕ AxisFallback m)

abbrev RankedPrime (k m : ℕ) :=
  (WangSlot k m × (Bool ⊕ RankedAxis.Marker)) ⊕ AxisFallback m

structure RankedAxisParameters (k m : ℕ) where
  prime : RankedPrime k m → ℕ
  prime_isPrime : ∀ i, (prime i).Prime
  prime_injective : Function.Injective prime
  coprime_arithmetic : ∀ i, (prime i).Coprime (order (fourValueLayout 0))
  block_counts : ∀ (i : WangSlot k m) (a : Bool) (j : Option RankedAxis.Marker),
    let p := prime (.inr (i.1,i.2.2,a,false))
    let q := match j with
      | none => prime (.inr (i.1,i.2.2,a,true))
      | some j => prime (.inl (i,.inr j))
    ∃ l r : ℕ, 0 < l ∧ 0 < r ∧ prime (.inl (i,.inl a)) = l*p+r*q

namespace RankedAxisParameters

variable {k m : ℕ} (s : RankedAxisParameters k m)

abbrev axisRow (i : WangSlot k m) (a : Bool) : RankedRow k m := .inr (.inl (i,a))
abbrev fallbackRow (i : AxisFallback m) : RankedRow k m := .inr (.inr i)

def low (i : WangSlot k m) (a : Bool) := s.prime (.inl (i,.inl a))
def marker (i : WangSlot k m) (j : RankedAxis.Marker) := s.prime (.inl (i,.inr j))
def fallback (i : AxisFallback m) := s.prime (.inr i)

theorem prime_coprime {i j : RankedPrime k m} (h : i ≠ j) :
    (s.prime i).Coprime (s.prime j) :=
  (Nat.coprime_primes (s.prime_isPrime i) (s.prime_isPrime j)).mpr
    (fun e => h (s.prime_injective e))

instance low_neZero (i : WangSlot k m) (a : Bool) : NeZero (s.low i a) :=
  ⟨(s.prime_isPrime _).ne_zero⟩

instance marker_neZero (i : WangSlot k m) (j : RankedAxis.Marker) : NeZero (s.marker i j) :=
  ⟨(s.prime_isPrime _).ne_zero⟩

instance fallback_neZero (i : AxisFallback m) : NeZero (s.fallback i) :=
  ⟨(s.prime_isPrime _).ne_zero⟩

def layout : SharedCoordinates.Layout (RankedRow k m) where
  lowSize
    | .inl i => (fourValueLayout 0).lowSize i
    | .inr (.inl (i,a)) => s.low i a
    | .inr (.inr _) => 1
  firstSize
    | .inl i => (fourValueLayout 0).firstSize i
    | .inr _ => 1
  secondSize
    | .inl i => (fourValueLayout 0).secondSize i
    | .inr (.inl (i,false)) => ∏ j, s.marker i j
    | .inr (.inl (_,true)) => 1
    | .inr (.inr i) => s.fallback i
  lowSize_pos
    | .inl i => (fourValueLayout 0).lowSize_pos i
    | .inr (.inl (_, _)) => (s.prime_isPrime _).pos
    | .inr (.inr _) => Nat.one_pos

noncomputable def markerCRT (i : WangSlot k m) :
    ZMod (s.layout.secondSize (axisRow i false)) ≃+* (∀ j, ZMod (s.marker i j)) := by
  change ZMod (∏ j, s.marker i j) ≃+* _
  apply ZMod.prodEquivPi (s.marker i)
  intro a b h
  exact s.prime_coprime (i := .inl (i,.inr a)) (j := .inl (i,.inr b))
    (by intro e; cases e; exact h rfl)

noncomputable def observeMarker (i : WangSlot k m) (j : RankedAxis.Marker) :
    Factor s.layout →+ ZMod (s.marker i j) :=
  ((Pi.evalAddMonoidHom _ j).comp (s.markerCRT i).toAddMonoidHom).comp
    ((AddMonoidHom.snd ..).comp (privateUseful s.layout (axisRow i false)))

def observeFallback (i : AxisFallback m) : Factor s.layout →+ ZMod (s.fallback i) :=
  (AddMonoidHom.snd ..).comp (privateUseful s.layout (fallbackRow i))

def firstBlock (i : WangSlot k m) (a : Bool) := s.fallback (i.1,i.2.2,a,false)

def secondBlock (i : WangSlot k m) (a : Bool) : Option RankedAxis.Marker → ℕ
  | none => s.fallback (i.1,i.2.2,a,true)
  | some j => s.marker i j

instance firstBlock_neZero (i : WangSlot k m) (a : Bool) : NeZero (s.firstBlock i a) :=
  ⟨(s.prime_isPrime _).ne_zero⟩

instance secondBlock_neZero (i : WangSlot k m) (a : Bool) (j : Option RankedAxis.Marker) :
    NeZero (s.secondBlock i a j) := by
  cases j with
  | none => exact ⟨(s.prime_isPrime (.inr (i.1,i.2.2,a,true))).ne_zero⟩
  | some j => exact ⟨(s.prime_isPrime (.inl (i,.inr j))).ne_zero⟩

theorem blockCounts_exist (i : WangSlot k m) (a : Bool) (j : Option RankedAxis.Marker) :
    ∃ l r : ℕ, 0 < l ∧ 0 < r ∧ s.low i a = l*s.firstBlock i a+r*s.secondBlock i a j :=
  s.block_counts i a j

noncomputable def blocks (i : WangSlot k m) (a : Bool) (j : Option RankedAxis.Marker) :
    let h := s.blockCounts_exist i a j
    LabeledBlocks (ZMod (s.low i a)) (Fin h.choose) (Fin h.choose_spec.choose)
      (s.firstBlock i a) (s.secondBlock i a j) :=
  LabeledBlocks.digit _ _ _ _ _ (s.blockCounts_exist i a j).choose_spec.choose_spec.2.2

end RankedAxisParameters
end TranslationTiling.FiniteCompiler.Packed
