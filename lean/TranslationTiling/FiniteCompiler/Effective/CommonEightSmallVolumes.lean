import TranslationTiling.FiniteCompiler.Effective.CommonEightCompiler

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight
open _root_.TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters
open SharedCoordinates Compiler.Effective Compiler.StripLift FiniteCompiler.Effective
open scoped BigOperators

noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 2500000
attribute [local irreducible] slotSearchCap slotPrimeAt

private theorem reservedThreshold_mono {X Y : ℕ} (P : ℕ) (hXY : X ≤ Y) :
    reservedThreshold X P ≤ reservedThreshold Y P := by
  have hlog : Stacking.differenceLog X ≤ Stacking.differenceLog Y :=
    Nat.add_le_add_right (Nat.log_mono_right (Nat.mul_le_mul_left _ hXY)) _
  unfold reservedThreshold
  gcongr

private theorem reservedPrimeThreshold_mono {X Y : ℕ} (P : ℕ) (hX : 2313 ≤ X) (hXY : X ≤ Y) :
    reservedPrimeThreshold X P ≤ reservedPrimeThreshold Y P := by
  have hlog : Stacking.differenceLog X ≤ Stacking.differenceLog Y :=
    Nat.add_le_add_right (Nat.log_mono_right (Nat.mul_le_mul_left _ hXY)) _
  simp only [reservedPrimeThreshold,if_pos hX,if_pos (hX.trans hXY)]
  gcongr

private theorem reservedCap_mono {X Y : ℕ} (P : ℕ) (hXY : X ≤ Y) :
    reservedCap X P ≤ reservedCap Y P := Nat.mul_le_mul_left _ (reservedThreshold_mono P hXY)

private theorem arithmeticBaseline_length_exact : slotArithmeticTestCap=422 := rfl

private theorem compileSlot_twoOrThree_volume (T : LeanWang.TileSet) (hlo : 2 ≤ T.length)
    (hhi : T.length ≤ 3) :
    let nr := rankedSlotOrders 1 1
    scaledCubeCount (compileSlotWith T 1 1 1) ≤ rectangularVolumeCap (fun j => (slotAssemblyRadii 1 1 1).getD j 0)
      nr.2 (nr.1 / 35 / nr.2) 1952366959 := by
  have hv := (compileSlotWith_narrowVolume T (k := 1) (m := 1) (w := 1) (by omega) (by decide)
    (by exact hhi)).2.2.2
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
  have hprime : Nat.Prime 1952366959 := by
    rw [Nat.prime_def_minFac]
    decide +kernel
  have hq := reservedPrimeCap_le_of_prime hprime
    ((reservedPrimeThreshold_mono P (le_max_left ..) hX).trans_lt hM)
  have hvol := hv.trans (rectangularVolumeCap_mono ((reservedPrimeCap_four_le _ _).trans hq))
  exact hvol

private theorem compileSlot_twoDigit_volume (T : LeanWang.TileSet)
    (hlo : 4 ≤ T.length) (hhi : T.length ≤ 9) {count q : ℕ}
    (hcount : (numericalSlotTests T (rankedSlotOrders 2 1).1 2 1 1).length.succ ≤ count)
    (hq : q.Prime)
    (hM : reservedPrimeThreshold (slotStackTestCap 5793952 count) 5793952 < q) :
    let nr := rankedSlotOrders 2 1
    scaledCubeCount (compileSlotWith T 2 1 1) ≤ rectangularVolumeCap (fun j => (slotAssemblyRadii 2 1 1).getD j 0)
      nr.2 (nr.1/35/nr.2) q := by
  have hv := (compileSlotWith_narrowVolume T (k := 2) (m := 1) (w := 1) (by omega) (by decide)
    (by exact hhi)).2.2.2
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
  have ht : reservedPrimeThreshold X' P < q := by simpa only [X', hP] using hM
  have hvol := hv.trans (rectangularVolumeCap_mono ((reservedPrimeCap_four_le _ _).trans (reservedPrimeCap_le_of_prime hq
    ((reservedPrimeThreshold_mono P (le_max_left ..) hX).trans_lt ht))))
  exact hvol

theorem oneDigitCubeCount (T : LeanWang.TileSet) (hlo : 2≤T.length) (hhi : T.length≤3) :
    (compileSlotWith T 1 1 1).length ≤ 2^974 := by
  apply Nat.le_of_mul_le_mul_left _ discardedOrder_pos
  exact (compileSlot_twoOrThree_volume T hlo hhi).trans (by decide +kernel)

theorem twoDigitCubeCount (T : LeanWang.TileSet) (hlo : 4≤T.length) (hhi : T.length≤9) :
    (compileSlotWith T 2 1 1).length ≤ 2^1085 := by
  apply Nat.le_of_mul_le_mul_left _ discardedOrder_pos
  by_cases he : T.length=4
  · have hp : Nat.Prime 10650360373 := by rw [Nat.prime_def_minFac]; decide +kernel
    have hv := compileSlot_twoDigit_volume T hlo hhi (numericalSlotTests_length_four T _ he) hp
      (by simp only [slotDeckCap,arithmeticBaseline_length_exact]; decide +kernel)
    exact hv.trans (by decide +kernel)
  · have hp : Nat.Prime 12547704431 := by rw [Nat.prime_def_minFac]; decide +kernel
    have hv := compileSlot_twoDigit_volume T hlo hhi (numericalSlotTests_length_small T _ 2 (Or.inr rfl)) hp
      (by simp only [slotDeckCap,arithmeticBaseline_length_exact]; decide +kernel)
    exact hv.trans (by decide +kernel)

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

private def widthOneVolume (k : ℕ) : ℕ :=
  let nr := rankedSlotOrders k 1
  let P := assemblyPrimeCap 1 (slotPrimeCap k 1)
  let X := slotStackTestCap P (slotDeckCap k 1 (3^k))
  rectangularVolumeCap (fun j => (slotAssemblyRadii k 1 1).getD j 0) nr.2 (nr.1/35/nr.2)
    (reservedCap X P)

private theorem widthOneVolumeCheck {k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 6) :
    widthOneVolume k ≤ discardedOrder*2^(121*k+867+k/6) := by
  have hA : fallbackCap 1 = 2208 := slotSearchCap_2048_4
  interval_cases k
  all_goals simp only [widthOneVolume,slotDeckCap,arithmeticBaseline_length_exact,
    assemblyPrimeCap,slotStackPrimeCap,slotPrimeCap,show (1:ℕ) ≠ 0 by decide,ite_false,
    slotAssemblyRadii,slotOffsetFactorCap,markerCap,SlotParameters.lowCap,
    show ¬ 24 ≤ (1:ℕ) by decide,separateMarkerCap,separateLowCap,hA,Nat.mul_one,
    Nat.reduceAdd,Nat.reduceMul,Nat.reduceEqDiff,Nat.reduceSub,Nat.min_self,and_true,
    slotSearchCap_2208_18,widthOneCap_6217728_6, widthOneCap_2208_24, widthOneCap_6641664_8, widthOneCap_2208_30, widthOneCap_7065600_10, widthOneCap_2208_36, widthOneCap_7489536_12]
  all_goals decide +kernel

/-- Count the cyclic order and the support of width-one digits using their prime tables. -/
theorem compileSlotWith_widthOne_bound (T : LeanWang.TileSet) {k : ℕ}
    (hk : 3 ≤ k) (hk' : k ≤ 6) (hn : 0 < T.length) (hn' : T.length ≤ 3^k) :
    let U := compileSlotWith T k 1 1
    U ≠ [] ∧ FaceConnected U ∧ (LeanWang.TilesPlane T ↔ TranslationTiling.Tiles U) ∧
      U.length ≤ 2^(121*k+867+k/6) := by
  obtain ⟨hne,hconn,hiff,hv⟩ := compileSlotWith_narrowVolume T (k := k) (m := 1) (w := 1)
    hn (by decide) (by simpa only [show slotRadix 1 1 = 3 by decide] using hn')
  let nr := rankedSlotOrders k 1
  let P := assemblyPrimeCap 1 (slotPrimeCap k 1)
  let X := slotStackTestCap P (numericalSlotTests T nr.1 k 1 1).length.succ
  let Y := slotStackTestCap P (slotDeckCap k 1 (3^k))
  have hXY : X ≤ Y := max_le_max_left _ (max_le_max_left _ (by
    simpa only [show slotRadix 1 1 = 3 by decide] using numericalSlotTests_length T nr.1 k 1 1))
  have hq : reservedPrimeCap X P ≤ reservedCap Y P :=
    (reservedPrimeCap_le_reservedCap X P).trans (reservedCap_mono P hXY)
  have hvol : scaledCubeCount (compileSlotWith T k 1 1) ≤ widthOneVolume k :=
    hv.trans (rectangularVolumeCap_mono ((reservedPrimeCap_four_le _ _).trans hq))
  exact ⟨hne,hconn,hiff,Nat.le_of_mul_le_mul_left (hvol.trans (widthOneVolumeCheck hk hk'))
    discardedOrder_pos⟩


end
end TranslationTiling.FiniteCompiler.Packed.CommonEight
