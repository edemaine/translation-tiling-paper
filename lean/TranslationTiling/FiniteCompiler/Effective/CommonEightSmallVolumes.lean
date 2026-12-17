import TranslationTiling.FiniteCompiler.Effective.CommonTernaryRectangle
import TranslationTiling.FiniteCompiler.Effective.CommonEightFastPrime
import TranslationTiling.FiniteCompiler.Effective.CommonEightCompiler

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight
open _root_.TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters
open SharedCoordinates Compiler.Effective Compiler.StripLift FiniteCompiler.Effective Compiler.Size
open scoped BigOperators

noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 2500000
attribute [local irreducible] slotSearchCap slotPrimeAt compileSlotWith reservedPrimeCapWith

private theorem reservedPrimeThreshold_mono {X Y : ℕ} (P : ℕ) (hX : 2313 ≤ X) (hXY : X ≤ Y) :
    reservedPrimeThreshold X P ≤ reservedPrimeThreshold Y P := by
  have hlog : Stacking.differenceLog X ≤ Stacking.differenceLog Y :=
    Nat.add_le_add_right (Nat.log_mono_right (Nat.mul_le_mul_left _ hXY)) _
  simp only [reservedPrimeThreshold,if_pos hX,if_pos (hX.trans hXY)]
  gcongr

private theorem arithmeticBaseline_length_exact : slotArithmeticTestCap=422 := rfl

private theorem compileSlot_twoOrThree_volume (T : LeanWang.TileSet) (hlo : 2 ≤ T.length)
    (hhi : T.length ≤ 3) :
    let nr := rankedSlotOrders 1 1
    scaledCubeCount (compileSlotWith T 1 1 1) ≤ 294120*16384*(nr.1/35)*1952366959 := by
  have hv := compileSlotWith_sparseVolumeScaled T (k:=1) 16384 (by decide) (by omega) hhi (by decide +kernel)
  let nr := rankedSlotOrders 1 1
  let P := assemblyPrimeCap 1 (slotPrimeCap 1 1)
  let X := slotStackTestCap P (numericalSlotTests T nr.1 1 1 1).length.succ
  let X' := slotStackTestCap P (slotDeckCap 1 1 3 - 24*3)
  have hX : X ≤ X' := max_le_max_left _ (max_le_max_left _ (numericalSlotTests_length_small T nr.1 1 (Or.inl rfl)))
  have hA : fallbackCap 1 = 2208 := slotSearchCap_2048_4
  have hB : separateMarkerCap 1 1 = 2432 := by
    rw [separateMarkerCap,hA]
    exact slotSearchCap_2208_6
  have hC : separateLowCap 1 1 = 5369952 := by
    rw [separateLowCap,hA,hB]
    exact slotSearchCap_5369856_2
  have hP : P = 5369952 := by
    simp only [P,assemblyPrimeCap,slotPrimeCap,slotStackPrimeCap,markerCap,SlotParameters.lowCap,
      show ¬ 24 ≤ (1 : ℕ) by decide,show (1 : ℕ) ≠ 0 by decide,ite_eq_right,hA,hB,hC]
    decide
  have hM : reservedPrimeThreshold X' P < 1952366959 := by
    unfold X'
    rw [hP]
    simp only [slotDeckCap,arithmeticBaseline_length_exact]
    decide +kernel
  have hprime : Nat.Prime 1952366959 :=
    windowLucasWithBits_prime (bits:=32) (a:=3) (fs:=[2,3,3,108464831]) (by decide +kernel)
  have hq := reservedPrimeCap_le_of_prime hprime
    ((reservedPrimeThreshold_mono P (le_max_left ..) hX).trans_lt hM)
  exact hv.trans (Nat.mul_le_mul_left _ ((reservedPrimeCap_four_le _ _).trans hq))

private theorem compileSlot_twoDigit_volume (T : LeanWang.TileSet)
    (hlo : 4 ≤ T.length) (hhi : T.length ≤ 9) {count q : ℕ}
    (hcount : (numericalSlotTests T (rankedSlotOrders 2 1).1 2 1 1).length.succ ≤ count)
    (hstack : ∀ X, 2313≤X → X≤slotStackTestCap 5793952 count →
      reservedPrimeCapWith true X 5793952≤q) :
    let nr := rankedSlotOrders 2 1
    scaledCubeCount (compileSlotWith T 2 1 1) ≤ 294120*(nr.1/35)*q := by
  have hv := compileSlotWith_sparseVolume T (k:=2) (by omega) hhi (by decide +kernel)
  let nr := rankedSlotOrders 2 1
  let P := assemblyPrimeCap 1 (slotPrimeCap 2 1)
  let X := slotStackTestCap P (numericalSlotTests T nr.1 2 1 1).length.succ
  let X' := slotStackTestCap P count
  have hX : X ≤ X' := max_le_max_left _ (max_le_max_left _ hcount)
  have hA : fallbackCap 1 = 2208 := slotSearchCap_2048_4
  have hB : separateMarkerCap 2 1 = 2624 := by
    rw [separateMarkerCap,hA]
    exact slotSearchCap_2208_12
  have hC : separateLowCap 2 1 = 5793952 := by
    rw [separateLowCap,hA,hB]
    exact slotSearchCap_5793792_4
  have hP : P = 5793952 := by
    simp only [P,assemblyPrimeCap,slotPrimeCap,slotStackPrimeCap,markerCap,SlotParameters.lowCap,
      show ¬ 24 ≤ (1 : ℕ) by decide,show (1 : ℕ) ≠ 0 by decide,ite_eq_right,hA,hB,hC]
    decide
  have hq : reservedPrimeCapWith true X P≤q := by
    rw [hP]
    apply hstack X (le_max_left ..)
    change X≤slotStackTestCap P count at hX
    rwa [hP] at hX
  exact hv.trans (Nat.mul_le_mul_left _ hq)

private theorem eighthPower_le_of_volume {T : Tile 3} {V e : ℕ}
    (h : scaledCubeCount T ≤ V) (hV : (V/discardedOrder)^8≤2^e) : T.length^8≤2^e :=
  (Nat.pow_le_pow_left ((Nat.le_div_iff_mul_le discardedOrder_pos).mpr
    (by simpa only [mul_comm T.length discardedOrder] using h)) 8).trans hV

theorem oneDigitCubeCount (T : LeanWang.TileSet) (hlo : 2≤T.length) (hhi : T.length≤3) :
    (compileSlotWith T 1 1 1).length^8 ≤ 2^5667 :=
  eighthPower_le_of_volume (compileSlot_twoOrThree_volume T hlo hhi) (by decide +kernel)

theorem fourTileCubeCount (T : LeanWang.TileSet) (hT : T.length=4) :
    (compileSlotWith T 2 1 1).length^8 ≤ 2^6175 := by
  have hp : Nat.Prime 108939599 :=
    windowLucasWithBits_prime (bits:=32) (a:=13) (fs:=[2,103,528833]) (by decide +kernel)
  have hv := compileSlot_twoDigit_volume T (by omega) (by omega)
    (numericalSlotTests_length_four T _ hT) (q:=108939599) (by
      intro X _ hX
      apply reservedPrimeCap_four_grid hp (by decide)
        (hX.trans (by decide +kernel))
        (by decide)
      unfold Stacking.GridFits
      decide +kernel)
  exact eighthPower_le_of_volume hv (by decide +kernel)

theorem twoDigitCubeCount (T : LeanWang.TileSet) (hlo : 5≤T.length) (hhi : T.length≤9) :
    (compileSlotWith T 2 1 1).length^8 ≤ 2^6230 := by
  have hp : Nat.Prime 12547704431 :=
    windowLucasWithBits_prime (bits:=40) (a:=11) (fs:=[2, 5, 1613, 777911]) (by decide +kernel)
  have hv := compileSlot_twoDigit_volume T (by omega) hhi
    (numericalSlotTests_length_small T _ 2 (Or.inr rfl)) (q:=12547704431) (by
      intro X hX hXY
      apply (reservedPrimeCap_four_le ..).trans
      apply reservedPrimeCap_le_of_prime hp
      exact (reservedPrimeThreshold_mono 5793952 hX hXY).trans_lt
        (by simp only [slotDeckCap,arithmeticBaseline_length_exact]; decide +kernel))
  exact eighthPower_le_of_volume hv (by decide +kernel)

private theorem widthOneCap_6217728_6 : slotSearchCap 6217728 6 = 6217952 := by
  apply slotSearchCap_eq_short (by decide) (by decide)
  let primes := [6217741, 6217747, 6217777, 6217789, 6217811, 6217817]
  have h : ∀ p ∈ primes, p ∈ slotPrimeInterval 6217728 6217952 := by
    simp only [primes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,mem_slotPrimeInterval]
    norm_num
  have hs : primes.toFinset ⊆ (slotPrimeInterval 6217728 6217952).toFinset := by
    intro p hp
    exact List.mem_toFinset.mpr (h p (List.mem_toFinset.mp hp))
  exact (show 6 ≤ primes.toFinset.card by decide).trans
    ((Finset.card_le_card hs).trans (List.toFinset_card_le _))

private theorem widthOneCap_2208_24 : slotSearchCap 2208 24 = 3008 := by
  apply slotSearchCap_eq_short (by decide) (by decide)
  let primes := [2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273,
      2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341,
      2347, 2351, 2357, 2371, 2377, 2381]
  have h : ∀ p ∈ primes, p ∈ slotPrimeInterval 2208 3008 := by
    simp only [primes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,mem_slotPrimeInterval]
    norm_num
  have hs : primes.toFinset ⊆ (slotPrimeInterval 2208 3008).toFinset := by
    intro p hp
    exact List.mem_toFinset.mpr (h p (List.mem_toFinset.mp hp))
  exact (show 24 ≤ primes.toFinset.card by decide).trans
    ((Finset.card_le_card hs).trans (List.toFinset_card_le _))

private theorem widthOneCap_6641664_8 : slotSearchCap 6641664 8 = 6641952 := by
  apply slotSearchCap_eq_short (by decide) (by decide)
  let primes := [6641669, 6641671, 6641681, 6641683, 6641693, 6641699, 6641707, 6641717]
  have h : ∀ p ∈ primes, p ∈ slotPrimeInterval 6641664 6641952 := by
    simp only [primes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,mem_slotPrimeInterval]
    norm_num
  have hs : primes.toFinset ⊆ (slotPrimeInterval 6641664 6641952).toFinset := by
    intro p hp
    exact List.mem_toFinset.mpr (h p (List.mem_toFinset.mp hp))
  exact (show 8 ≤ primes.toFinset.card by decide).trans
    ((Finset.card_le_card hs).trans (List.toFinset_card_le _))

private theorem widthOneCap_2208_30 : slotSearchCap 2208 30 = 3200 := by
  apply slotSearchCap_eq_short (by decide) (by decide)
  let primes := [2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273,
      2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341,
      2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393,
      2399, 2411, 2417]
  have h : ∀ p ∈ primes, p ∈ slotPrimeInterval 2208 3200 := by
    simp only [primes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,mem_slotPrimeInterval]
    norm_num
  have hs : primes.toFinset ⊆ (slotPrimeInterval 2208 3200).toFinset := by
    intro p hp
    exact List.mem_toFinset.mpr (h p (List.mem_toFinset.mp hp))
  exact (show 30 ≤ primes.toFinset.card by decide).trans
    ((Finset.card_le_card hs).trans (List.toFinset_card_le _))

private theorem widthOneCap_7065600_10 : slotSearchCap 7065600 10 = 7065952 := by
  apply slotSearchCap_eq_short (by decide) (by decide)
  let primes := [7065601, 7065607, 7065629, 7065637, 7065649, 7065671, 7065673, 7065679, 7065683,
      7065689]
  have h : ∀ p ∈ primes, p ∈ slotPrimeInterval 7065600 7065952 := by
    simp only [primes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,mem_slotPrimeInterval]
    norm_num
  have hs : primes.toFinset ⊆ (slotPrimeInterval 7065600 7065952).toFinset := by
    intro p hp
    exact List.mem_toFinset.mpr (h p (List.mem_toFinset.mp hp))
  exact (show 10 ≤ primes.toFinset.card by decide).trans
    ((Finset.card_le_card hs).trans (List.toFinset_card_le _))

private theorem widthOneCap_2208_36 : slotSearchCap 2208 36 = 3392 := by
  apply slotSearchCap_eq_short (by decide) (by decide)
  let primes := [2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273,
      2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341,
      2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393,
      2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467]
  have h : ∀ p ∈ primes, p ∈ slotPrimeInterval 2208 3392 := by
    simp only [primes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,mem_slotPrimeInterval]
    norm_num
  have hs : primes.toFinset ⊆ (slotPrimeInterval 2208 3392).toFinset := by
    intro p hp
    exact List.mem_toFinset.mpr (h p (List.mem_toFinset.mp hp))
  exact (show 36 ≤ primes.toFinset.card by decide).trans
    ((Finset.card_le_card hs).trans (List.toFinset_card_le _))

private theorem widthOneCap_7489536_12 : slotSearchCap 7489536 12 = 7489952 := by
  apply slotSearchCap_eq_short (by decide) (by decide)
  let primes := [7489541, 7489549, 7489561, 7489567, 7489579, 7489607, 7489609, 7489619, 7489633,
      7489649, 7489681, 7489709]
  have h : ∀ p ∈ primes, p ∈ slotPrimeInterval 7489536 7489952 := by
    simp only [primes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,mem_slotPrimeInterval]
    norm_num
  have hs : primes.toFinset ⊆ (slotPrimeInterval 7489536 7489952).toFinset := by
    intro p hp
    exact List.mem_toFinset.mpr (h p (List.mem_toFinset.mp hp))
  exact (show 12 ≤ primes.toFinset.card by decide).trans
    ((Finset.card_le_card hs).trans (List.toFinset_card_le _))

private def shortMarkerCap (k : ℕ) := [2816,3008,3200,3392].getD (k-3) 0
private def shortLowCap (k : ℕ) := [6217952,6641952,7065952,7489952].getD (k-3) 0

private theorem shortCaps {k : ℕ} (hk : 3≤k) (hK : k≤6) :
    markerCap k 1 = shortMarkerCap k ∧ SlotParameters.lowCap k 1 = shortLowCap k := by
  have hA : fallbackCap 1 = 2208 := slotSearchCap_2048_4
  interval_cases k <;> simp only [markerCap,SlotParameters.lowCap,show ¬24≤(1:ℕ) by decide,
    ite_false,separateMarkerCap,separateLowCap,hA,Nat.mul_one,Nat.reduceMul,
    slotSearchCap_2208_18,widthOneCap_6217728_6,widthOneCap_2208_24,widthOneCap_6641664_8,
    widthOneCap_2208_30,widthOneCap_7065600_10,widthOneCap_2208_36,widthOneCap_7489536_12]
  all_goals exact ⟨rfl,rfl⟩

private theorem shortAssemblyPrimeCap {k : ℕ} (hk : 3≤k) (hK : k≤6) :
    assemblyPrimeCap 1 (slotPrimeCap k 1) = shortLowCap k := by
  obtain ⟨hb,hc⟩ := shortCaps hk hK
  unfold assemblyPrimeCap slotStackPrimeCap slotPrimeCap
  rw [if_neg (by decide : (1:ℕ)≠0),hb,hc,show fallbackCap 1=2208 from slotSearchCap_2048_4]
  interval_cases k <;> rfl

private def shortRadius (k : ℕ) :=
  max (2^68) (shortLowCap k * shortMarkerCap k ^ 3 * 2208^2)

private theorem shortFrameBound {k : ℕ} (hk : 3≤k) (hK : k≤6) :
    sparseFrameOverhead (Rails.RectangularStrips.tightCountCap
      (fun j => (slotAssemblyRadii k 1 1).getD j 0))
      (55*(numericalSlotLows k 1).sum+7) ≤ (rankedSlotOrders k 1).2 := by
  by_cases h3 : k=3
  · subst k
    decide +kernel
  have hk4 : 4 ≤ k := by omega
  obtain ⟨hb,hc⟩ := shortCaps hk hK
  have hr : slotAssemblyRadius k 1 1 ≤ shortRadius k := by
    unfold slotAssemblyRadius shortRadius
    rw [show fourValueRadius 0=2^68 by rfl,show min 1 (1+1-1)=1 by decide,pow_one]
    apply max_le_max_left
    simpa only [hb,hc,show fallbackCap 1=2208 from slotSearchCap_2048_4]
      using slotOffsetFactorCap_le k 1
  have ha := (tightCount_mono _ _ (fun j hj => (slotAssemblyRadii_le hj).trans hr)).trans_eq
    (tightCount_const (shortRadius k))
  apply (sparseFrameOverhead_mono ha le_rfl).trans
  interval_cases k <;> decide +kernel

private def widthOneStackCap (k : ℕ) : ℕ :=
  [30413680819,2259372779773,8694088722931910,790816268652042550].getD (k-3) 0

private def widthOneExponent (k : ℕ) : ℕ := [7039,7897,8813,9694].getD (k-3) 0

private theorem widthOneVolumeCheck {k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 6) :
    ((294120*((rankedSlotOrders k 1).1/35)*widthOneStackCap k)/discardedOrder)^8 ≤
      2^(widthOneExponent k) := by
  interval_cases k <;> decide +kernel

private theorem widthOne_stack {k X : ℕ} (hk : 3≤k) (hK : k≤6) (hX : 2313≤X)
    (hXY : X≤slotStackTestCap (shortLowCap k) (slotDeckCap k 1 (3^k)-1133)) :
    reservedPrimeCapWith true X (shortLowCap k) ≤ widthOneStackCap k := by
  by_cases h₃ : k=3
  · subst k
    change reservedPrimeCapWith true X (shortLowCap 3) ≤ 30413680819
    have hp : Nat.Prime 30413680819 :=
      windowLucasWithBits_prime (bits:=40) (a:=2) (fs:=[2,3,31,593,275741]) (by decide +kernel)
    exact reservedPrimeCap_four_grid hp (by decide) (hXY.trans (by decide +kernel))
      (by decide) (by unfold Stacking.GridFits; decide +kernel)
  by_cases h₄ : k=4
  · subst k
    change reservedPrimeCapWith true X (shortLowCap 4) ≤ 2259372779773
    have hp : Nat.Prime 2259372779773 :=
      windowLucasWithBits_prime (bits:=48) (a:=5) (fs:=[2,2,3,757,248720033]) (by decide +kernel)
    exact reservedPrimeCap_four_grid hp (by decide) (hXY.trans (by decide +kernel))
      (by decide) (by unfold Stacking.GridFits; decide +kernel)
  have hK' : 5≤k := by omega
  have ht := reservedPrimeThreshold_mono (shortLowCap k) hX hXY
  refine (reservedPrimeCap_four_le ..).trans ((reservedPrimeCap_le_twice_threshold ..).trans
    ((Nat.mul_le_mul_left 2 ht).trans ?_))
  interval_cases k <;> decide +kernel

theorem tenTileCubeCount (T : LeanWang.TileSet) (hT : T.length=10) :
    (compileSlotWith T 3 1 1).length^8 ≤ 2^6999 := by
  have hv := compileSlotWith_sparseVolume T (k:=3) (by omega) (by omega)
    (shortFrameBound (by decide) (by decide))
  let P := assemblyPrimeCap 1 (slotPrimeCap 3 1)
  let X := slotStackTestCap P (numericalSlotTests T (rankedSlotOrders 3 1).1 3 1 1).length.succ
  have hP : P = shortLowCap 3 := shortAssemblyPrimeCap (by decide) (by decide)
  have hp : Nat.Prime 958950149 :=
    windowLucasWithBits_prime (bits:=32) (a:=2) (fs:=[2,2,13,41,97,4637]) (by decide +kernel)
  have hq : reservedPrimeCapWith true X P ≤ 958950149 := by
    unfold X
    rw [hP]
    have hX : slotStackTestCap (shortLowCap 3)
        (numericalSlotTests T (rankedSlotOrders 3 1).1 3 1 1).length.succ ≤
        slotStackTestCap (shortLowCap 3) 9791 :=
      max_le_max_left _ (max_le_max_left _ (numericalSlotTests_length_ten T _ hT))
    exact reservedPrimeCap_four_grid hp (by decide) (hX.trans (by decide +kernel))
      (by decide) (by unfold Stacking.GridFits; decide +kernel)
  exact eighthPower_le_of_volume (hv.trans (Nat.mul_le_mul_left _ hq)) (by decide +kernel)

theorem compileSlotWith_widthOne_eighthPower (T : LeanWang.TileSet) {k : ℕ}
    (hk : 3 ≤ k) (hk' : k ≤ 6) (hn : 0 < T.length) (hn' : T.length ≤ 3^k) :
    (compileSlotWith T k 1 1).length^8 ≤ 2^(widthOneExponent k) := by
  have hv := compileSlotWith_sparseVolume T hn hn' (shortFrameBound hk hk')
  let nr := rankedSlotOrders k 1
  let P := assemblyPrimeCap 1 (slotPrimeCap k 1)
  let X := slotStackTestCap P (numericalSlotTests T nr.1 k 1 1).length.succ
  let Y := slotStackTestCap P (slotDeckCap k 1 (3^k)-1133)
  have hXY : X ≤ Y := max_le_max_left _ (max_le_max_left _ (by
    simpa only [show slotRadix 1 1 = 3 by decide] using numericalSlotTests_length_tight T nr.1 k 1 1))
  have hp : P = shortLowCap k := shortAssemblyPrimeCap hk hk'
  have hq : reservedPrimeCapWith true X P ≤ widthOneStackCap k := by
    rw [hp]
    apply widthOne_stack hk hk' (show 2313≤X from le_max_left ..)
    rw [← hp]
    exact hXY
  exact eighthPower_le_of_volume (hv.trans (Nat.mul_le_mul_left _ hq)) (widthOneVolumeCheck hk hk')

end
end TranslationTiling.FiniteCompiler.Packed.CommonEight
