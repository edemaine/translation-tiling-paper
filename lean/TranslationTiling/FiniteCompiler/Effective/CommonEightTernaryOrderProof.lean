import TranslationTiling.FiniteCompiler.Effective.CommonSlotRankedLayout
import TranslationTiling.FiniteCompiler.Effective.CommonEightPrimeWindows0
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
  oldCount0 : 48 ≤ (slotPrimeInterval 2208 2591).length
  markerCount0 : 48 ≤ (slotPrimeInterval 1024 1373).length
  lowCount0 : 16 ≤ (slotPrimeInterval 3062336 3062621).length
  lowCountSeven : 14 ≤ (slotPrimeInterval 3062336 3062557).length
  oldCount1 : 174 ≤ (slotPrimeInterval 2208 3593).length
  markerCount1 : 174 ≤ (slotPrimeInterval 1024 2339).length
  lowCount1 : 58 ≤ (slotPrimeInterval 6332288 6333127).length
  oldCount2 : 678 ≤ (slotPrimeInterval 2208 7993).length
  markerCount2 : 678 ≤ (slotPrimeInterval 1024 6571).length
  lowCount2 : 226 ≤ (slotPrimeInterval 19412096 19415911).length
  oldCount3 : 2352 ≤ (slotPrimeInterval 2208 24097).length
  markerCount3 : 2352 ≤ (slotPrimeInterval 1024 22573).length
  lowCount3 : 784 ≤ (slotPrimeInterval 62855744 62869837).length
  oldCount4 : 3882 ≤ (slotPrimeInterval 2208 40093).length
  markerCount4 : 3882 ≤ (slotPrimeInterval 1024 38447).length
  lowCount4 : 1294 ≤ (slotPrimeInterval 102562304 102585979).length


private theorem interval_count_mono {t t' b b' : ℕ} (ht : t'≤t) (hb : b≤b') :
    (slotPrimeInterval t b).length≤(slotPrimeInterval t' b').length := by
  rw [slotPrimeInterval_length,slotPrimeInterval_length]
  have h₁ := Nat.monotone_primeCounting hb
  have h₂ := Nat.monotone_primeCounting ht
  omega

private theorem markerShort_of_count {k : ℕ}
    (hc : 6*k≤(slotPrimeInterval 2208 (2208+32*(6*k+1))).length) :
    separateMarkerCap k 1=2208+32*(6*k+1) := by
  rw [separateMarkerCap,show fallbackCap 1=2208 from slotSearchCap_2048_4,Nat.mul_one]
  have hlog {v : ℕ} (hv : 128≤v) : 7≤Nat.log 2 v :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hv
  apply slotSearchCap_eq_short _ _ hc
  · have h := Nat.mul_le_mul_left (4*(2208+6*k+16))
      (Nat.add_le_add_right (hlog (v:=2208+6*k+16) (by omega)) 1)
    unfold guardedPrimeCap
    omega
  · let b := max 2208 (guardedPrimeCap (6*k+16))
    have hb : 2208≤b := le_max_left _ _
    have hg : 2≤Nat.log 2 (6*k+16)+1 := by
      have h := (Nat.le_log_iff_pow_le (by decide : 1<2) (by omega : 6*k+16≠0)).mpr
        (show 2^1≤6*k+16 by omega)
      omega
    have hm := (Nat.mul_le_mul_left (4*(6*k+16)) hg).trans (le_max_right (2208:ℕ) _)
    change 2208+32*(6*k+1)≤8*b
    change 4*(6*k+16)*2≤b at hm
    omega

private theorem markerShort (windows : WindowCertificate) {k : ℕ} (hk : 7≤k) (hK : k≤647) :
    separateMarkerCap k 1=2208+32*(6*k+1) := by
  apply markerShort_of_count
  by_cases h₀ : k≤8
  · exact (show 6*k≤48 by omega).trans
      (windows.oldCount0.trans (interval_count_mono le_rfl (by omega)))
  by_cases h₁ : k≤29
  · exact (show 6*k≤174 by omega).trans
      (windows.oldCount1.trans (interval_count_mono le_rfl (by omega)))
  by_cases h₂ : k≤113
  · exact (show 6*k≤678 by omega).trans
      (windows.oldCount2.trans (interval_count_mono le_rfl (by omega)))
  by_cases h₃ : k≤392
  · exact (show 6*k≤2352 by omega).trans
      (windows.oldCount3.trans (interval_count_mono le_rfl (by omega)))
  · exact (show 6*k≤3882 by omega).trans
      (windows.oldCount4.trans (interval_count_mono le_rfl (by omega)))

private theorem low_eq {k : ℕ} (hk : 7≤k) (i : ℕ) :
    rankedLowAt k 1 i=slotPrimeAt (811*separateMarkerCap k 1) (2*k) i := by
  simp only [rankedLowAt,separateLowThreshold,show k≠1 by omega, show k≠2 by omega,
    show ¬k≤6 by omega,show ¬24≤(1:ℕ) by decide, false_and,and_false,
    true_and,ite_false,ite_true,Nat.mul_one]

private theorem marker_eq {k : ℕ} (hk : 7≤k) (i j : ℕ) :
    rankedMarkerAt k 1 i j=slotPrimeAt 1024 (6*k) (j+3*i) := by
  simp only [rankedMarkerAt,separateMarkerThreshold,show k≠1 by omega, show k≠2 by omega,
    show ¬k≤6 by omega,show ¬24≤(1:ℕ) by decide, false_and,and_false,
    true_and,ite_false,ite_true,Nat.mul_one]

private theorem low_le (windows : WindowCertificate) {k i : ℕ} (hk : 7≤k) (hK : k≤647) (hi : i<2*k) :
    rankedLowAt k 1 i≤lowBound k := by
  rw [low_eq hk,markerShort windows hk hK]
  apply slotPrimeAt_le_window hi
  unfold lowBound
  by_cases h₀ : k=7
  · rw [if_pos h₀]
    exact (show 2*k≤14 by omega).trans
      (windows.lowCountSeven.trans (interval_count_mono (by omega) le_rfl))
  rw [if_neg h₀]
  by_cases h₁ : k≤8
  · rw [if_pos h₁]
    exact (show 2*k≤16 by omega).trans
      (windows.lowCount0.trans (interval_count_mono (by omega) le_rfl))
  rw [if_neg h₁]
  by_cases h₂ : k≤29
  · rw [if_pos h₂]
    exact (show 2*k≤58 by omega).trans
      (windows.lowCount1.trans (interval_count_mono (by omega) le_rfl))
  rw [if_neg h₂]
  by_cases h₃ : k≤113
  · rw [if_pos h₃]
    exact (show 2*k≤226 by omega).trans
      (windows.lowCount2.trans (interval_count_mono (by omega) le_rfl))
  rw [if_neg h₃]
  by_cases h₄ : k≤392
  · rw [if_pos h₄]
    exact (show 2*k≤784 by omega).trans
      (windows.lowCount3.trans (interval_count_mono (by omega) le_rfl))
  rw [if_neg h₄]
  exact (show 2*k≤1294 by omega).trans
    (windows.lowCount4.trans (interval_count_mono (by omega) le_rfl))

private theorem marker_le (windows : WindowCertificate) {k i j : ℕ} (hk : 7≤k) (hK : k≤647) (hi : i<2*k) (hj : j<3) :
    rankedMarkerAt k 1 i j≤markerBound k := by
  rw [marker_eq hk]
  apply slotPrimeAt_le_window (by omega)
  unfold markerBound
  by_cases h₀ : k≤8
  · rw [if_pos h₀]
    exact (show 6*k≤48 by omega).trans windows.markerCount0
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

private theorem markerSevenAt {j : ℕ} (hj : j<42) :
    slotPrimeAt 1024 42 j≤firstMarkers.getD j 0 := by
  have hj' : j<firstMarkers.length := hj
  apply slotPrimeAt_le_of_distinct hj (firstMarkers.take (j+1))
    ((firstMarkers_increasing.imp (fun h => h.ne) : firstMarkers.Nodup).sublist
      (List.take_sublist ..))
  · simp [List.length_take,hj']
  · intro p hp
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hp
    rw [List.getElem_take] at he
    have hi' : i<firstMarkers.length := by simp only [List.length_take] at hi; omega
    have hij : i≤j := by simp only [List.length_take] at hi; omega
    have hpr := firstMarkers_prime p (List.mem_of_mem_take hp)
    refine ⟨hpr.1,hpr.2,?_⟩
    rw [List.getD_eq_getElem _ _ hj',←he]
    rcases hij.eq_or_lt with rfl|hl
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp firstMarkers_increasing i j hi' hj' hl).le

private theorem markerProd_le (windows : WindowCertificate) {k : ℕ} (hk : 7≤k) (hK : k≤647) :
    ((List.range (2*k)).map (fun i =>
      rankedMarkerAt k 1 i 0*rankedMarkerAt k 1 i 1*rankedMarkerAt k 1 i 2)).prod≤markerProduct k := by
  by_cases he : k=7
  · subst k
    have hb : markerProduct 7 =
        ((List.range 14).map (fun i => firstMarkers.getD (3*i) 0 *
          firstMarkers.getD (1+3*i) 0 * firstMarkers.getD (2+3*i) 0)).prod := by decide +kernel
    rw [hb]
    apply List.prod_map_le_prod_map₀ _ _ (fun _ _ => Nat.zero_le _)
    intro i hi
    have hi' := List.mem_range.mp hi
    simp only [marker_eq (k:=7) le_rfl,zero_add]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (markerSevenAt (by omega)) (markerSevenAt (by omega)))
      (markerSevenAt (by omega))
  · rw [markerProduct,if_neg he,show 6*k=3*(2*k) by omega,pow_mul]
    let f := fun i => rankedMarkerAt k 1 i 0*rankedMarkerAt k 1 i 1*rankedMarkerAt k 1 i 2
    let b := markerBound k^3
    have h (i : ℕ) (hi : i∈List.range (2*k)) : f i≤b := by
      have hi' := List.mem_range.mp hi
      unfold f b
      rw [show markerBound k^3=markerBound k*markerBound k*markerBound k by ring]
      exact Nat.mul_le_mul
        (Nat.mul_le_mul (marker_le windows hk hK hi' (j:=0) (by decide))
          (marker_le windows hk hK hi' (j:=1) (by decide)))
        (marker_le windows hk hK hi' (j:=2) (by decide))
    calc
      _ ≤ ((List.range (2*k)).map (fun _ => b)).prod :=
        List.prod_map_le_prod_map₀ f _ (fun _ _ => Nat.zero_le _) h
      _ = _ := by simp [List.prod_replicate,b]

private theorem lowProd_le (windows : WindowCertificate) {k : ℕ} (hk : 7≤k) (hK : k≤647) :
    ((List.range (2*k)).map (rankedLowAt k 1)).prod≤lowBound k^(2*k) := by
  calc
    _ ≤ ((List.range (2*k)).map (fun _ => lowBound k)).prod :=
      List.prod_map_le_prod_map₀ _ _ (fun _ _ => Nat.zero_le _)
        (fun i hi => low_le windows hk hK (List.mem_range.mp hi))
    _ = _ := by simp [List.prod_replicate]

private theorem lowProd_ge {k : ℕ} (hk : 7≤k) :
    2^(22*k)≤((List.range (2*k)).map (rankedLowAt k 1)).prod := by
  rw [show 22*k=11*(2*k) by omega,pow_mul]
  calc
    _ = ((List.range (2*k)).map (fun _ => (2:ℕ)^11)).prod := by
      simp [List.map_const, List.prod_replicate]
    _ ≤ _ := by
      apply List.prod_map_le_prod_map₀ _ _ (fun _ _ => Nat.zero_le _)
      intro i hi
      rw [low_eq hk]
      have hc : 2208≤separateMarkerCap k 1 := by
        unfold separateMarkerCap
        rw [show fallbackCap 1=2208 from slotSearchCap_2048_4]
        exact threshold_le_slotSearchCap ..
      exact (show 2^11≤811*separateMarkerCap k 1 by omega).trans

        (slotPrimeAt_spec (List.mem_range.mp hi)).2.1.le

/-- The fixed arithmetic frame, low period, and ranked prime bounds. -/
theorem ternaryOrders_of_range (windows : WindowCertificate) {k : ℕ} (hk : 7≤k) (hK : k≤647) :
    (rankedSlotOrders k 1).1/35≤2^735*lowBound k^(4*k)*markerProduct k*fallbackProduct ∧
    2^(158+22*k)≤(rankedSlotOrders k 1).2 := by
  let L := ((List.range (2*k)).map (rankedLowAt k 1)).prod
  let M := ((List.range (2*k)).map (fun i =>
    rankedMarkerAt k 1 i 0*rankedMarkerAt k 1 i 1*rankedMarkerAt k 1 i 2)).prod
  let F := ArithmeticMarkers.CommonEight.fullOrder/35
  have hf : ((List.range (4*1)).map (rankedFallbackAt k 1)).prod = fallbackProduct := by
    have he : rankedFallbackAt k 1 = Packed.SlotParameters.slotFallbackAt 1 := by
      funext i
      exact if_neg (by omega : ¬(k=2 ∧ (1:ℕ)=1))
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
    have h₀ : F≤2^735 := ArithmeticMarkers.CommonEight.fixed_bounds.2
    calc
      _ ≤ 2^735*(lowBound k^(4*k)*markerProduct k*fallbackProduct) :=
        Nat.mul_le_mul h₀ (Nat.mul_le_mul (Nat.mul_le_mul hL (markerProd_le windows hk hK))
          (le_refl fallbackProduct))
      _ = _ := by ac_rfl
  · rw [pow_add]
    simp only [rankedSlotOrders,Nat.mul_one]
    exact Nat.mul_le_mul ArithmeticMarkers.CommonEight.fixed_bounds.1 (lowProd_ge hk)

end TranslationTiling.FiniteCompiler.Packed.CommonEight
