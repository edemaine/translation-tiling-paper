import TranslationTiling.FiniteCompiler.Effective.ArithmeticMarkerDeck
import TranslationTiling.FiniteCompiler.Effective.QuotientKernel

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers

open Compiler Compiler.Effective FiniteCompiler.Effective SharedCoordinates Packed
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

def quotientOrder := reducedOrder (order layout)

theorem quotientOrder_pos : 0 < quotientOrder := by
  unfold quotientOrder
  rw [order_eq]
  decide +kernel

theorem quotientOrder_coprime : quotientOrder.Coprime discardedOrder := by
  unfold quotientOrder
  rw [order_eq]
  decide +kernel

theorem quotientOrder_dvd : quotientOrder ∣ order layout :=
  reducedOrder_dvd _ (discardedOrder_dvd_layout _)

instance : NeZero quotientOrder := ⟨quotientOrder_pos.ne'⟩

private theorem row_divisors (i : Row) :
    layout.lowSize i ^ 2 ∣ quotientOrder ∧ layout.firstSize i ∣ quotientOrder ∧
      layout.secondSize i ∣ quotientOrder := by
  have h := rowModulus_dvd_reduced layout i
  unfold rowModulus at h
  exact ⟨(dvd_mul_right ..).trans ((dvd_mul_right ..).trans h),
    (dvd_mul_left ..).trans ((dvd_mul_right ..).trans h),(dvd_mul_left ..).trans h⟩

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
    ((baseFrame.ownFirst_dvd i).trans (row_divisors i).2.1)
    (row_divisors i).2.2 (allLowCodes j)

private theorem lineCode_full (i : Ordinary) : FullFibres quotientOrder_dvd (lineCode i) := by
  unfold lineCode
  rw [← first_owner i]
  exact fullFibres_invarianceCodes _ lowList_dvd (row_divisors _).2.1
    (row_divisors _).2.2 (allLowCodes none)

private theorem modulus_dvd (i : Ordinary) (j : ZMod (count i)) : moduli i j ∣ quotientOrder := by
  by_cases h : j = 0
  · subst j
    rw [moduli_zero,← first_owner i]
    exact (row_divisors _).2.1
  · obtain ⟨k,rfl⟩ := labelIndex_surj i h
    rw [moduli_label]
    exact (baseFrame.marker_dvd_second i k).trans (row_divisors _).2.2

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
  simp only [baseline,dependenceMasks,List.mem_append,List.mem_map,List.mem_finRange,true_and] at hA
  rcases hA with (((hl|⟨i,rfl⟩)|hs)|⟨i,rfl⟩)|⟨t,rfl⟩
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hl
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact ownCode_full _ _ _
  · exact lineCode_full i
  · obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl <;> exact ownCode_full _ _ _
  · exact fullFibres_shift _ (rowActivation_full i) (center i)
  · unfold SeedRows.seedRaw seedCodes
    apply fullFibres_flatMap
    intro j _
    unfold seedBatchCodes
    dsimp only
    obtain ⟨hr,ha,hb⟩ := row_divisors (seedRow t)
    exact fullFibres_activationBatchCodes _ rfl hr ha hb
      (otherLows_dvd (seedRow t)) (by change 1225 ∣ quotientOrder; unfold quotientOrder; rw [order_eq]; decide +kernel)

end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers
