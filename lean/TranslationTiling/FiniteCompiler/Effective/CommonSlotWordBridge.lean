import TranslationTiling.FiniteCompiler.Effective.CommonArithmeticObservations
import TranslationTiling.FiniteCompiler.Effective.SlotRankedWords
import TranslationTiling.FiniteCompiler.EightGuardedSystem
import TranslationTiling.FiniteCompiler.Effective.CommonPackedPatternCorrect
import TranslationTiling.FiniteCompiler.Effective.FourValueDigits

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight

open EightSmall Effective Packed
open scoped Classical

open PairSmall (Code pEquiv qEquiv)
noncomputable section

local instance slotWordFrame : SeedFrame := compactSeedFrame

def slotRadix (m w : ℕ) := m.choose w * 3^w

/-- Choose a positive digit length divisible by four, including at
one input tile. -/
def slotLengthParameter (n : ℕ) : ℕ := max 1 (Nat.log 2 (Nat.log 2 n)/4)

def slotPackedDigits (n t : ℕ) : ℕ := max 1 (Nat.clog (slotRadix (4*t) (3*t)) n)

theorem slotRadix_one_lt {t : ℕ} (ht : 0 < t) : 1 < slotRadix (4*t) (3*t) := by
  have h : 0 < (4*t).choose (3*t) := Nat.choose_pos (by omega)
  have hpow : 3 ≤ 3^(3*t) := by
    convert Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (show 1 ≤ 3*t by omega) using 1
  exact (by decide : 1 < 3).trans_le (hpow.trans (Nat.le_mul_of_pos_left _ h))

theorem slotPackedDigits_capacity (n t : ℕ) (ht : 0 < t) :
    n ≤ (slotRadix (4*t) (3*t))^slotPackedDigits n t := by
  have hD := slotRadix_one_lt ht
  apply (Nat.le_pow_clog hD _).trans
  exact Nat.pow_le_pow_right (by omega) (le_max_right ..)

def slotWordEquiv (k m w : ℕ) :
    Fin ((slotRadix m w)^k) ≃ (Fin k → SlotWords.Word m w 3) :=
  SlotWords.rankedWordTuple k m w

def slotState {m w : ℕ} (v : SlotWords.Word m w 3) (i : Fin m) : Option (Fin 3) :=
  if h : i ∈ v.1.val then some (v.2 ⟨i,h⟩) else none

theorem slotState_uses {m w : ℕ} (v : SlotWords.Word m w 3) (i : Fin m) (j : Fin 3) :
    slotState v i = some j ↔ SlotWords.Uses v i j := by
  unfold slotState SlotWords.Uses
  split
  · rename_i h
    exact ⟨fun he => ⟨h,Option.some.inj he⟩,fun ⟨_,he⟩ => congrArg some he⟩
  · rename_i h
    constructor
    · intro he
      cases he
    · rintro ⟨hi,_⟩
      exact (h hi).elim

theorem slotState_meets {m w : ℕ} (hw : w ≤ m) (v : SlotWords.Word m w 3)
    (S : Finset (Fin m)) (hS : S.card = m+1-w) :
    ∃ i : {i // i ∈ S}, slotState v i ≠ none := by
  by_contra! h
  have hd : Disjoint S v.1.val := by
    apply Finset.disjoint_left.mpr
    intro i hi hv
    have he := h ⟨i,hi⟩
    simp [slotState,hv] at he
  have hcard := Finset.card_union_of_disjoint hd
  have hc := Finset.card_le_card (Finset.subset_univ (S ∪ v.1.val))
  rw [Finset.card_univ,Fintype.card_fin] at hc
  have hv := v.1.property
  omega

def arithmeticRow (i : Fin 16) : ArithmeticMarkers.CommonEight.Row :=
  ⟨i.val,by have := i.isLt; change i.val < 18; omega⟩

def arithmeticColumn (i : Fin 16) : Fin 18 := ⟨i.val,by have := i.isLt; omega⟩

def wangColumn (g : Bool) : Fin 18 := atC (if g then 1 else 0)

theorem arithmeticColumn_val (i : Fin 16) : (arithmeticColumn i).val = i.val := rfl

theorem wangColumn_val (g : Bool) : (wangColumn g).val = if g then 17 else 16 := by
  cases g <;> decide +kernel

theorem arithmetic_arity (D : ℕ) (i : Fin 16) :
    ArithmeticMarkers.CommonEight.cycleArity (arithmeticRow i) = EightSmall.arity D (arithmeticColumn i) := by
  have hbase : ∀ i : Fin 16,
      ArithmeticMarkers.CommonEight.cycleArity (arithmeticRow i) = EightSmall.arity 1 (arithmeticColumn i) :=
    by decide +kernel
  rw [hbase]
  unfold EightSmall.arity
  generalize h : roleEquiv.symm (arithmeticColumn i) = j
  rcases j with j | j | j
  · rfl
  · rfl
  · have he : atC j = arithmeticColumn i := by
      change roleEquiv (.inr (.inr j)) = _
      rw [← h,Equiv.apply_symm_apply]
    have hc : ∀ j : Fin 2, 16 ≤ (atC j).val := by decide +kernel
    have := hc j
    rw [he,arithmeticColumn_val] at this
    omega

theorem arithmetic_slope (i : Fin 16) :
    (ArithmeticMarkers.CommonEight.slope i : ℤ) = EightSmall.slope (arithmeticColumn i) :=
  (by decide +kernel : ∀ j : Fin 16,
    (ArithmeticMarkers.CommonEight.slope j : ℤ) = EightSmall.slope (arithmeticColumn j)) i

theorem wang_slope (g : Bool) : EightSmall.slope (wangColumn g) = if g then 0 else 2 := by
  cases g <;> decide +kernel

end
end TranslationTiling.FiniteCompiler.Packed.CommonEight
