import TranslationTiling.FiniteCompiler.Effective.CommonArithmeticCorrectness
import TranslationTiling.FiniteCompiler.Effective.QuotientMaskCodes

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonEight

open Compiler Compiler.Effective FiniteCompiler.Effective SharedCoordinates Packed
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

theorem quotientOrder_pos : 0 < quotientOrder := by decide +kernel

theorem quotientOrder_dvd : quotientOrder ∣ order layout := by
  rw [order_eq,quotient_factor]; exact dvd_mul_right _ _

instance : NeZero quotientOrder := ⟨quotientOrder_pos.ne'⟩

theorem row_divisors (i : Row) :
    layout.lowSize i ^ 2 ∣ quotientOrder ∧ layout.firstSize i ∣ quotientOrder ∧
      layout.secondSize i ∣ quotientOrder :=
  (by decide +kernel : ∀ i : Row, layout.lowSize i ^ 2 ∣ quotientOrder ∧
    layout.firstSize i ∣ quotientOrder ∧ layout.secondSize i ∣ quotientOrder) i

private theorem low_dvd (i : Row) : layout.lowSize i ∣ quotientOrder :=
  (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (row_divisors i).1

private theorem lowList_dvd (r : ℕ) (hr : r ∈ lowList) : r ∣ quotientOrder := by
  obtain ⟨i,rfl⟩ := (lowList_mem r).mp hr
  exact low_dvd i

private theorem allLowCodes (j : Option Row) (c : ℕ × ℕ) (hc : c ∈ lowCodes j) :
    c.1 ∣ quotientOrder := by
  obtain ⟨i,rfl⟩ := (lowCodes_spec j c).mp hc
  exact low_dvd i

private theorem otherLows_dvd (i : Row) (r : ℕ) (hr : r ∈ otherLows i) :
    r ∣ quotientOrder := lowList_dvd r (List.mem_of_mem_filter hr)

private theorem ownCode_full (i : Row) (h : Plane) (j : Option Row) :
    FullFibres quotientOrder_dvd (ownCode i h j) :=
  fullFibres_invarianceCodes _ lowList_dvd
    (row_divisors (storage i)).2.1 (row_divisors (storage i)).2.2 (allLowCodes j)

private theorem lineCode_full (i : Ordinary) : FullFibres quotientOrder_dvd (lineCode i) :=
  ownCode_full _ _ _

theorem modulus_dvd (i : Ordinary) (j : ZMod (count i)) : moduli i j ∣ quotientOrder := by
  by_cases h : j = 0
  · subst j
    exact (baseFrame.moduli_dvd_first i).trans (row_divisors _).2.1
  · exact (baseFrame.moduli_dvd_second i j h).trans (row_divisors _).2.2

private theorem rowActivation_full (i : Ordinary) : FullFibres quotientOrder_dvd (rowActivation i) := by
  unfold rowActivation numericalSlotActivation
  apply fullFibres_flatMap
  intro l _
  apply fullFibres_flatMap
  intro z _
  unfold numericalBatchPoints
  apply fullFibres_filter quotientOrder_dvd
  intro x y he
  apply congruences_congr _ he
  intro c hc
  simp only [numericalSlotRecord,List.map_singleton,List.mem_append,List.mem_singleton,
    List.mem_map,List.mem_range] at hc
  rcases hc with (rfl|⟨r,hr,rfl⟩)|⟨j,hj,rfl⟩
  · exact (low_ordinary i ▸ (row_divisors (ordinaryRow i)).1)
  · exact otherLows_dvd _ _ hr
  · change ((baseFrame.read i).moduliList.getD j 0) ∣ quotientOrder
    have hjc : j < count i := by simpa [Read.moduliList] using hj
    have hm := (baseFrame.read i).moduliList_get (j : ZMod (count i))
    rw [ZMod.val_natCast_of_lt hjc] at hm
    rw [hm]
    exact modulus_dvd i _

set_option allowUnsafeReducibility true in
attribute [local irreducible] ownCode lineCode in
theorem baseline_full :
    ∀ A ∈ baseline, FullFibres quotientOrder_dvd A := by
  intro A hA
  simp only [baseline,baselineWith,dependenceMasks,List.mem_append,List.mem_map,List.mem_finRange,true_and] at hA
  rcases hA with (((hl|⟨i,rfl⟩)|hs)|⟨i,rfl⟩)|⟨t,rfl⟩
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hl
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact ownCode_full _ _ _
  · exact lineCode_full i
  · obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl <;> exact ownCode_full _ _ _
  · exact fullFibres_shift _ (rowActivation_full i) (center i)
  · unfold seedRaw CommonVerticalSeed.raw
    apply fullFibres_flatMap
    intro j _
    have hr : (CommonVerticalSeed.low t)^2 ∣ quotientOrder := by
      change 53^2 ∣ quotientOrder
      rw [← boardSeeds.low_eq]
      exact (row_divisors boardSeeds.row).1
    have ha : CommonVerticalSeed.a t ∣ quotientOrder := (boardSeeds.firstDivisor t).trans (row_divisors (seedRow t)).2.1
    have hb : CommonVerticalSeed.b t ∣ quotientOrder := (boardSeeds.secondDivisor t).trans (row_divisors (seedRow t)).2.2
    exact fullFibres_activationBatchCodes _ rfl hr ha hb (otherLows_dvd (seedRow t))
      (by change 35 ∣ quotientOrder; decide +kernel)

end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonEight
