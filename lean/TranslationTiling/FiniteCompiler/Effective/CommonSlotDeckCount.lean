import TranslationTiling.FiniteCompiler.Effective.CommonSlotDeck
import TranslationTiling.FiniteCompiler.Effective.CommonSlotVolumeBound

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters

open EightSmall Effective Packed
open scoped Classical BigOperators
open PairSmall (Code pEquiv qEquiv)
noncomputable section

local instance slotDeckCountFrame : SeedFrame := compactSeedFrame
set_option maxRecDepth 8000

variable {k m w : ℕ} {T : LeanWang.TileSet} (c : Code T ((slotRadix m w)^k))
local instance slotDeckCountAlphabet : AlphabetFamily (system c) := EightSmall.family c
variable (s : SlotParameters k m)

/-- A common upper bound for the fixed arithmetic tests. -/
def slotArithmeticTestCap : ℕ := 422

def slotDeckCap (k m D : ℕ) :=
  2530 + slotArithmeticTestCap + 20*(2*k*m+4*m) +
    (6*k*m+2*m)*(21+2*k*m+4*m) + 2*k*2^m + 72*D^2

private theorem arithmetic_card : Fintype.card ArithmeticMarkers.CommonEight.Row = 16 := by
  rw [Subsingleton.elim Compiler.columnFintype (Fin.fintype 16)]
  exact Fintype.card_fin _

private theorem row_card : Fintype.card (SlotRow k m) = 16+2*k*m+4*m := by
  simp only [SlotRow,WangSlot,SlotFallback,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,arithmetic_card]
  ring

private theorem patterns_length (D : ℕ) (a : Code T D) :
    (EightSmall.patterns a).length ≤ 2313+72*D^2 := by
  have hs : Sudoku.EightPartialWord.codes5.length + Sudoku.EightPartialWord.codes7.length = 990 :=
    by decide +kernel
  have hq : Fintype.card (EightSmall.QueryIndex D) = 72*D^2 := by
    simp only [EightSmall.QueryIndex,Fintype.card_prod,Fintype.card_fin]
    rw [Fintype.card_congr pEquiv,Fintype.card_congr qEquiv]
    simp only [Fintype.card_fin]
    ring
  unfold EightSmall.patterns
  simp only [List.length_append,List.length_map,Finset.length_toList,hs]
  apply Nat.add_le_add (by decide)
  -- Assign each padding test a distinct omitted diagonal query.
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (queryUsed a)
  apply le_trans _ (h.trans (Finset.card_univ.trans hq)).le
  apply Nat.add_le_add_left
  let f : Fin 2 × Units5 × Fin D → QueryIndex D :=
    fun z => (z.1.castSucc, z.2.1, qEquiv.symm 0, z.2.2, z.2.2)
  apply Finset.card_le_card_of_injOn f
  · intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => (Nat.not_lt_of_ge hz') h.1⟩
  · rintro ⟨g,u,i⟩ _ ⟨g',u',i'⟩ _ he
    simp only [f,Prod.mk.injEq,Fin.ext_iff,Fin.val_castSucc] at he ⊢
    exact ⟨he.1,he.2.1,he.2.2.2.1⟩

theorem slotDeck_length (hwm : w ≤ m) :
    (s.slotDeck c hwm).length ≤ slotDeckCap k m ((slotRadix m w)^k) := by
  let r := Fintype.card (SlotRow k m)
  have hmarker : s.markerDeck.length ≤ (6*k*m)*(1+r) := by
    unfold markerDeck
    rw [List.length_flatMap]
    calc
      _ ≤ ((Finset.univ : Finset (WangSlot k m × Fin 3)).toList.map fun _ => 1+r).sum := by
        apply listSumMap_le
        rintro ⟨i,j⟩ _
        simp only [markerTests,List.length_cons,List.length_map,Finset.length_toList]
        have h : ((Finset.univ : Finset (SlotRow k m)).erase (wangRow i)).card ≤ r :=
          Finset.card_erase_le.trans_eq Finset.card_univ
        omega
      _ = _ := by simp [r,WangSlot,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  have hfallback : s.fallbackDeck.length ≤ (2*m)*(1+r) := by
    unfold fallbackDeck
    rw [List.length_flatMap]
    calc
      _ ≤ ((Finset.univ : Finset (Bool × Fin m)).toList.map fun _ => 1+r).sum := by
        apply listSumMap_le
        rintro ⟨g,i⟩ _
        simp only [fallbackTests,List.length_cons,List.length_map,Finset.length_toList]
        have h : ((Finset.univ : Finset (SlotRow k m)).filter fun a => a ∉ controls g i).card ≤ r :=
          (Finset.card_filter_le _ _).trans_eq Finset.card_univ
        omega
      _ = _ := by simp [r,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  have ha : (s.activationDeck hwm).length ≤ 2*k*2^m := by
    have hc : Fintype.card {S : Finset (Fin m) // S.card = m+1-w} ≤ 2^m :=
      (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq
        (by rw [Fintype.card_finset,Fintype.card_fin])
    unfold activationDeck
    rw [List.length_flatMap]
    simp only [List.length_map,Finset.length_toList,Finset.card_univ]
    let a := Fintype.card {S : Finset (Fin m) // S.card = m+1-w}
    change (((Finset.univ : Finset (Bool × Fin k)).toList).map
      (Function.const _ a)).sum ≤ 2*k*2^m
    rw [List.map_const,List.sum_replicate,Finset.length_toList,Finset.card_univ,
      Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
    exact Nat.mul_le_mul_left _ hc
  have hseed : (s.seedDeck c).length ≤ 216 := by
    rw [seedDeck,List.length_map,Finset.length_toList,Finset.card_univ]
    exact ArithmeticMarkers.CommonVerticalSeed.template_count.le.trans (by decide)
  have hg : (s.guardDeck c).length ≤ 2313+72*((slotRadix m w)^k)^2 := by
    unfold guardDeck
    simpa [guardDeck] using patterns_length _ c
  have hanchor : s.anchorTests.length = 16*(2*k*m+4*m) := by
    simp only [anchorTests,List.length_map,Finset.length_toList,Finset.card_univ,Fintype.card_prod,
      Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,arithmetic_card,
      AddedRow,WangSlot,SlotFallback]
    ring
  have hcombine : s.markerDeck.length+s.fallbackDeck.length ≤ (6*k*m+2*m)*(21+2*k*m+4*m) := by
    apply (Nat.add_le_add hmarker hfallback).trans
    rw [← Nat.add_mul,show r = 16+2*k*m+4*m from row_card]
    calc
      _ = (6*k*m+2*m)*(17+2*k*m+4*m) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  simp only [slotDeck,List.length_cons,List.length_append,hanchor,arithmeticTiles,List.length_map]
  have ha := ArithmeticMarkers.CommonEight.baseline_length
  unfold slotDeckCap
  unfold slotArithmeticTestCap
  omega

end
end TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters
