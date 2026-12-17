import TranslationTiling.FiniteCompiler.Effective.CommonSlotRankedLayout
import TranslationTiling.FiniteCompiler.Effective.CommonEightPrimeWindowCheck
import TranslationTiling.FiniteCompiler.Effective.CommonEightTernaryChecks

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight

open Compiler.Size Compiler.Effective
open _root_.TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters
open TranslationTiling.Studies.EightTernary (markerBound lowBound markerProduct fallbackProduct)

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
attribute [local irreducible] slotSearchCap slotPrimeAt

/-- Prime counts used to bound the ternary slot order. -/
structure WindowCertificate : Prop where
  markerCountThree : 18 ≤ (slotPrimeInterval 1024 1151).length
  markerCountSix : 36 ≤ (slotPrimeInterval 1024 1283).length
  markerCountTwelve : 72 ≤ (slotPrimeInterval 1024 1549).length
  lowCountTwelve : 24 ≤ (slotPrimeInterval 388799 389089).length
  markerCount1 : 174 ≤ (slotPrimeInterval 1024 2339).length
  lowCount1 : 58 ≤ (slotPrimeInterval 587089 587749).length
  markerCount2 : 678 ≤ (slotPrimeInterval 1024 6571).length
  lowCount2 : 226 ≤ (slotPrimeInterval 1649321 1652513).length
  markerCount3 : 2352 ≤ (slotPrimeInterval 1024 22573).length
  lowCount3 : 784 ≤ (slotPrimeInterval 5665823 5678077).length
  markerCount4 : 3882 ≤ (slotPrimeInterval 1024 38447).length
  lowCount4 : 1294 ≤ (slotPrimeInterval 9650197 9670931).length


private theorem interval_count_mono {t t' b b' : ℕ} (ht : t'≤t) (hb : b≤b') :
    (slotPrimeInterval t b).length≤(slotPrimeInterval t' b').length := by
  rw [slotPrimeInterval_length,slotPrimeInterval_length]
  have h₁ := Nat.monotone_primeCounting hb
  have h₂ := Nat.monotone_primeCounting ht
  omega

private theorem low_eq {k : ℕ} (hk : 11≤k) (i : ℕ) :
    rankedLowAt k 1 i=slotPrimeAt (251*lastTernaryMarker k) (2*k) i := by
  simp only [rankedLowAt,separateLowThreshold,show k≠1 by omega, show k≠2 by omega,
    show ¬k≤10 by omega,show ¬24≤(1:ℕ) by decide, false_and,and_false,
    true_and,ite_false,ite_true,Nat.mul_one,hk]

private theorem marker_eq {k : ℕ} (hk : 11≤k) (i j : ℕ) :
    rankedMarkerAt k 1 i j=slotPrimeAt 1024 (6*k) (j+3*i) := by
  simp only [rankedMarkerAt,separateMarkerThreshold,show k≠1 by omega, show k≠2 by omega,
    show ¬k≤10 by omega,show ¬24≤(1:ℕ) by decide, false_and,and_false,
    true_and,ite_false,ite_true,Nat.mul_one]

private theorem marker_le (windows : WindowCertificate) {k i j : ℕ} (hk : 11≤k) (hK : k≤647) (hi : i<2*k) (hj : j<3) :
    rankedMarkerAt k 1 i j≤markerBound k := by
  rw [marker_eq hk]
  apply slotPrimeAt_le_window (by omega)
  unfold markerBound
  rw [if_neg (by omega : ¬k≤10)]
  by_cases h₀ : k≤12
  · rw [if_pos h₀]
    exact (show 6*k≤72 by omega).trans windows.markerCountTwelve
  rw [if_neg h₀]
  by_cases h₁ : k≤29
  · rw [if_pos h₁]
    exact (show 6*k≤174 by omega).trans windows.markerCount1
  rw [if_neg h₁]
  by_cases h₂ : k≤113
  · rw [if_pos h₂]
    exact (show 6*k≤678 by omega).trans windows.markerCount2
  rw [if_neg h₂]
  by_cases h₃ : k≤392
  · rw [if_pos h₃]
    exact (show 6*k≤2352 by omega).trans windows.markerCount3
  rw [if_neg h₃]
  exact (show 6*k≤3882 by omega).trans windows.markerCount4

private theorem low_le (windows : WindowCertificate) {k i : ℕ} (hk : 11≤k) (hK : k≤647) (hi : i<2*k) :
    rankedLowAt k 1 i≤lowBound k := by
  rw [low_eq hk]
  apply slotPrimeAt_le_window hi
  unfold lowBound
  have hlast : lastTernaryMarker k≤markerBound k := by
    unfold lastTernaryMarker
    have h := marker_le windows hk hK (i:=2*k-1) (j:=2) (by omega) (by decide)
    rw [marker_eq hk,show 2+3*(2*k-1)=6*k-1 by omega] at h
    exact h
  have h₁ : ¬k≤10 := by omega
  rw [if_neg h₁]
  by_cases ht : k≤12
  · rw [if_pos ht]
    exact (show 2*k≤24 by omega).trans
      (windows.lowCountTwelve.trans (interval_count_mono (Nat.mul_le_mul_left 251
        (by simpa only [markerBound,if_neg h₁,if_pos ht] using hlast)) le_rfl))
  rw [if_neg ht]
  by_cases h₂ : k≤29
  · rw [if_pos h₂]
    exact (show 2*k≤58 by omega).trans
      (windows.lowCount1.trans (interval_count_mono (Nat.mul_le_mul_left 251 (by simpa only [markerBound,if_neg h₁,if_neg ht,if_pos h₂] using hlast)) le_rfl))
  rw [if_neg h₂]
  by_cases h₃ : k≤113
  · rw [if_pos h₃]
    exact (show 2*k≤226 by omega).trans
      (windows.lowCount2.trans (interval_count_mono (Nat.mul_le_mul_left 251 (by simpa only [markerBound,if_neg h₁,if_neg ht,if_neg h₂,if_pos h₃] using hlast)) le_rfl))
  rw [if_neg h₃]
  by_cases h₄ : k≤392
  · rw [if_pos h₄]
    exact (show 2*k≤784 by omega).trans
      (windows.lowCount3.trans (interval_count_mono (Nat.mul_le_mul_left 251 (by simpa only [markerBound,if_neg h₁,if_neg ht,if_neg h₂,if_neg h₃,if_pos h₄] using hlast)) le_rfl))
  rw [if_neg h₄]
  exact (show 2*k≤1294 by omega).trans
    (windows.lowCount4.trans (interval_count_mono (Nat.mul_le_mul_left 251 (by simpa only [markerBound,if_neg h₁,if_neg ht,if_neg h₂,if_neg h₃,if_neg h₄] using hlast)) le_rfl))

private theorem extend_product (f : ℕ → ℕ) {a b M c : ℕ} (hab : a≤b)
    (ha : ((List.range a).map f).prod≤c) (h : ∀ i<b, f i≤M) :
    ((List.range b).map f).prod≤c*M^(b-a) := by
  induction b, hab using Nat.le_induction with
  | base => simpa using ha
  | succ b hb ih =>
    rw [List.range_succ,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,
      show b+1-a=(b-a)+1 by omega,pow_succ,← mul_assoc]
    exact Nat.mul_le_mul (ih (fun i hi => h i (by omega))) (h b (by omega))

private theorem markerProd_le (windows : WindowCertificate) {k : ℕ} (hk : 11≤k) (hK : k≤647) :
    ((List.range (2*k)).map (fun i =>
      rankedMarkerAt k 1 i 0*rankedMarkerAt k 1 i 1*rankedMarkerAt k 1 i 2)).prod≤markerProduct k := by
  rw [markerProduct,if_neg (by omega : ¬k≤10)]
  let f := fun i => rankedMarkerAt k 1 i 0*rankedMarkerAt k 1 i 1*rankedMarkerAt k 1 i 2
  have block {v B : ℕ} (hw : 3*v ≤ (slotPrimeInterval 1024 B).length) :
      ∀ i < min (2*k) v, f i ≤ B^3 := by
    intro i hi
    have m (j : ℕ) (hj : j<3) : rankedMarkerAt k 1 i j≤B := by
      rw [marker_eq hk]
      exact slotPrimeAt_le_of_distinct (by omega) _ (slotPrimeInterval_nodup ..)
        (lt_of_lt_of_le (by omega : j+3*i < 3*v) hw) (fun _ hp => mem_slotPrimeInterval.mp hp)
    rw [show B^3 = B*B*B by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (m 0 (by decide)) (m 1 (by decide))) (m 2 (by decide))
  have h0 : ((List.range (min (2*k) 0)).map f).prod ≤ 1 := by simp
  have h1 := extend_product f (by omega) h0 (block (v:=6) windows.markerCountThree)
  have h2 := extend_product f (by omega) h1 (block (v:=12) windows.markerCountSix)
  have h3 := extend_product f (by omega) h2 (block (v:=24) windows.markerCountTwelve)
  have h4 := extend_product f (by omega) h3 (block (v:=58) windows.markerCount1)
  have h5 := extend_product f (by omega) h4 (block (v:=226) windows.markerCount2)
  have h6 := extend_product f (by omega) h5 (block (v:=784) windows.markerCount3)
  have h7 := extend_product f (by omega) h6 (block (v:=1294) windows.markerCount4)
  rw [min_eq_left (by omega : 2*k≤1294)] at h7 ⊢
  exact h7

private theorem lowProd_le (windows : WindowCertificate) {k : ℕ} (hk : 11≤k) (hK : k≤647) :
    ((List.range (2*k)).map (rankedLowAt k 1)).prod≤lowBound k^(2*k) := by
  calc
    _ ≤ ((List.range (2*k)).map (fun _ => lowBound k)).prod :=
      List.prod_map_le_prod_map₀ _ _ (fun _ _ => Nat.zero_le _)
        (fun i hi => low_le windows hk hK (List.mem_range.mp hi))
    _ = _ := by simp [List.prod_replicate]

private theorem lowProd_ge {k : ℕ} (hk : 11≤k) :
    2^(22*k)≤((List.range (2*k)).map (rankedLowAt k 1)).prod := by
  rw [show 22*k=11*(2*k) by omega,pow_mul]
  calc
    _ = ((List.range (2*k)).map (fun _ => (2:ℕ)^11)).prod := by
      simp [List.map_const, List.prod_replicate]
    _ ≤ _ := by
      apply List.prod_map_le_prod_map₀ _ _ (fun _ _ => Nat.zero_le _)
      intro i hi
      rw [low_eq hk]
      have hc : 1024<lastTernaryMarker k :=
        (slotPrimeAt_spec (threshold:=1024) (count:=6*k) (index:=6*k-1) (by omega)).2.1
      exact (show 2^11≤251*lastTernaryMarker k by omega).trans
        (slotPrimeAt_spec (List.mem_range.mp hi)).2.1.le

/-- The fixed arithmetic frame, low period, and ranked prime bounds. -/
theorem ternaryOrders_of_range (windows : WindowCertificate) {k : ℕ} (hk₀ : 7≤k) (hK : k≤647) :
    (rankedSlotOrders k 1).1/35≤2^562*lowBound k^(4*k)*markerProduct k*fallbackProduct ∧
    2^(109+22*k)≤(rankedSlotOrders k 1).2 := by
  by_cases hk : 11≤k
  swap
  · have h : k≤10 := by omega
    interval_cases k <;> decide +kernel
  let L := ((List.range (2*k)).map (rankedLowAt k 1)).prod
  let M := ((List.range (2*k)).map (fun i =>
    rankedMarkerAt k 1 i 0*rankedMarkerAt k 1 i 1*rankedMarkerAt k 1 i 2)).prod
  let F := ArithmeticMarkers.CommonEight.fullOrder/35
  have hf : ((List.range (4*1)).map (rankedFallbackAt k 1)).prod = fallbackProduct := by
    have he : rankedFallbackAt k 1 = ternaryFallback := by
      funext i
      simp [rankedFallbackAt,show k≠2 by omega,show 3≤k by omega]
    rw [he]
    decide +kernel
  have hF : ArithmeticMarkers.CommonEight.fullOrder = 35*F := by
    have h := ArithmeticMarkers.CommonEight.quotient_factor
    have hd : 35∣ArithmeticMarkers.CommonEight.fullOrder := by
      rw [h]
      exact ⟨ArithmeticMarkers.CommonEight.quotientOrder*(199*163),by ring⟩
    exact (Nat.mul_div_cancel' hd).symm
  have hL : L^2≤lowBound k^(4*k) := by
    rw [show 4*k=(2*k)*2 by omega,pow_mul]
    exact Nat.pow_le_pow_left (lowProd_le windows hk hK) 2
  constructor
  · simp only [rankedSlotOrders,Nat.mul_one,hf]
    change ArithmeticMarkers.CommonEight.fullOrder*(L^2*M*fallbackProduct)/35≤_
    rw [hF,mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
    have h₀ : F≤2^562 := ArithmeticMarkers.CommonEight.fixed_bounds.2
    calc
      _ ≤ 2^562*(lowBound k^(4*k)*markerProduct k*fallbackProduct) :=
        Nat.mul_le_mul h₀ (Nat.mul_le_mul (Nat.mul_le_mul hL (markerProd_le windows hk hK))
          (le_refl fallbackProduct))
      _ = _ := by ac_rfl
  · rw [pow_add]
    simp only [rankedSlotOrders,Nat.mul_one]
    exact Nat.mul_le_mul ArithmeticMarkers.CommonEight.fixed_bounds.1 (lowProd_ge hk)

end TranslationTiling.FiniteCompiler.Packed.CommonEight
