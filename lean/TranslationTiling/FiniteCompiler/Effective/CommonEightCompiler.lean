import TranslationTiling.FiniteCompiler.Effective.CommonSlotQuotient
import TranslationTiling.Compiler.SlotBound
import TranslationTiling.FiniteCompiler.Effective.CommonEightSparseStacked

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight
open _root_.TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters
open Compiler SharedCoordinates Compiler.Effective Compiler.StripLift FiniteCompiler.Effective
open scoped BigOperators Classical

noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 2500000
attribute [local irreducible] slotSearchCap slotPrimeAt

def slotPrimeCap (k m : ℕ) : ℕ :=
  max (fallbackCap m) (max (markerCap k m) (SlotParameters.lowCap k m))

def slotStackPrimeCap (Q : ℕ) : ℕ := max 4 (max slotBasePrimeCap Q)

def assemblyPrimeCap (m Q : ℕ) : ℕ :=
  slotStackPrimeCap (if m = 0 then 0 else Q)

/-- The same numerical compiler is used at every positive input length. -/
def compileSlotWith (T : LeanWang.TileSet) (k m w : ℕ) : Tile 3 :=
  let nr := rankedSlotOrders k m
  let Q := slotPrimeCap k m
  let P := assemblyPrimeCap m Q
  let L := numericalKernel nr.1 nr.2 :: numericalSlotTests T nr.1 k m w
  seedBestAssembly (((nr.1,P,slotStackTestCap P L.length),nr.2,slotAssemblyRadii k m w),L)

private theorem slotPrimeCap_primrec : Primrec (fun z : ℕ × ℕ => slotPrimeCap z.1 z.2) := by
  have h : Primrec (fun _ : ℕ × ℕ => order ArithmeticMarkers.CommonEight.layout) := Primrec.const _
  have hA : Primrec (fun z : ℕ × ℕ => fallbackCap z.2) := by unfold fallbackCap; fun_prop
  have hB := markerCap_primrec
  have hR := lowCap_primrec
  unfold slotPrimeCap
  exact Primrec.nat_max.comp hA (Primrec.nat_max.comp hB hR)

private theorem slotStackPrimeCap_primrec : Primrec slotStackPrimeCap := by
  unfold slotStackPrimeCap
  have h : Primrec (fun _ : ℕ => slotBasePrimeCap) := Primrec.const _
  fun_prop

private abbrev SlotInput := LeanWang.TileSet × ℕ × ℕ × ℕ

theorem compileSlotWith_computable :
    Computable (fun z : SlotInput => compileSlotWith z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  let coords (z : SlotInput) := (z.2.1,z.2.2.1)
  have hc : Primrec coords := by unfold coords; fun_prop
  let nr (z : SlotInput) := rankedSlotOrders (coords z).1 (coords z).2
  have hn : Primrec nr := rankedSlotOrders_primrec.comp hc
  let Q (z : SlotInput) := slotPrimeCap (coords z).1 (coords z).2
  have hQ : Primrec Q := slotPrimeCap_primrec.comp hc
  let P (z : SlotInput) := assemblyPrimeCap z.2.2.1 (Q z)
  have hP : Primrec P := by
    unfold P assemblyPrimeCap
    exact slotStackPrimeCap_primrec.comp (Primrec.ite (by fun_prop) (Primrec.const 0) hQ)
  let L (z : SlotInput) :=
    numericalKernel (nr z).1 (nr z).2 :: numericalSlotTests z.1 (nr z).1 z.2.1 z.2.2.1 z.2.2.2
  let args (z : SlotInput) : LeanWang.TileSet × ℕ × ℕ × ℕ × ℕ :=
    (z.1,(nr z).1,z.2.1,z.2.2.1,z.2.2.2)
  have hargs : Primrec args := by unfold args; fun_prop
  have hker := numericalKernel_primrec.comp hn
  have htests := numericalSlotTests_primrec.comp hargs
  have hL : Primrec L :=
    (Primrec.list_cons.comp hker htests).of_eq (by intro z; rfl)
  let X (z : SlotInput) := slotStackTestCap (P z) (L z).length
  let H (z : SlotInput) := slotAssemblyRadii z.2.1 z.2.2.1 z.2.2.2
  have hX : Primrec X := by
    have hs : Primrec (fun z => (P z).sqrt) := Primrec.nat_sqrt.comp hP
    unfold X slotStackTestCap
    fun_prop
  have hH : Primrec H := by
    have hA : Primrec (fun z : SlotInput => fallbackCap z.2.2.1) := by unfold fallbackCap; fun_prop
    have hB : Primrec (fun z : SlotInput => markerCap z.2.1 z.2.2.1) :=
      markerCap_primrec.comp hc
    have hC : Primrec (fun z : SlotInput => SlotParameters.lowCap z.2.1 z.2.2.1) :=
      lowCap_primrec.comp hc
    let D (z : SlotInput) := slotOffsetFactorCap z.2.1 z.2.2.1
    have hD : Primrec D := by
      unfold D slotOffsetFactorCap
      fun_prop
    let A (z : SlotInput) := D z ^ (min z.2.2.1 (z.2.2.1+1-z.2.2.2))
    have h : Primrec A := by
      unfold A
      simp only [show ∀ a b : ℕ, min a b = a-(a-b) by intro a b; omega]
      fun_prop
    have hm : Primrec (fun z : SlotInput × ℕ => max z.2 (A z.1)) :=
      Primrec.nat_max.comp Primrec.snd (h.comp Primrec.fst)
    have hwide : Primrec (fun z : SlotInput => ArithmeticMarkers.CommonEight.radii.map (fun x => max x (A z))) :=
      Primrec.list_map (Primrec.const ArithmeticMarkers.CommonEight.radii) hm
    change Primrec (fun z : SlotInput => if z.2.1 = 2 ∧ z.2.2.1 = 1 ∧ z.2.2.2 = 1
      then twoDigitStripRadii else ArithmeticMarkers.CommonEight.radii.map (fun x => max x (A z)))
    exact Primrec.ite (by fun_prop) (Primrec.const _) hwide
  let data (z : SlotInput) : GuardedAssemblyBySlopeData := ((((nr z).1,P z,X z),(nr z).2,H z),L z)
  have hdata : Primrec data :=
    (((Primrec.fst.comp hn).pair (hP.pair hX)).pair ((Primrec.snd.comp hn).pair hH)).pair hL
  exact (seedBestAssembly_computable.comp hdata.to_comp).of_eq (by intro z; rfl)

private theorem compileSlotWith_volume (T : LeanWang.TileSet) {k m w : ℕ}
    (hn : 0 < T.length) (hwm : w ≤ m) (hcap : T.length ≤ (slotRadix m w)^k) :
    let nr := rankedSlotOrders k m
    let Q := slotPrimeCap k m
    let P := assemblyPrimeCap m Q
    let X := slotStackTestCap P (numericalSlotTests T nr.1 k m w).length.succ
    let z : GuardedAssemblyBySlopeData := (((nr.1,P,X),nr.2,slotAssemblyRadii k m w),
      numericalKernel nr.1 nr.2 :: numericalSlotTests T nr.1 k m w)
    let U := compileSlotWith T k m w
    U ≠ [] ∧ FaceConnected U ∧ (LeanWang.TilesPlane T ↔ TranslationTiling.Tiles U) ∧
      scaledCubeCount U ≤ seedBestVolume z (nr.1/nr.2) := by
  obtain ⟨s,hs,hA,hB,hR⟩ := exists_ranked_parameters k m
  let Q := slotPrimeCap k m
  let P := assemblyPrimeCap m Q
  have hQ (i : SlotPrime k m) : s.prime i ≤ Q := by
    rcases i with ⟨i,_ | j⟩ | j
    · exact (hR i).trans ((le_max_right ..).trans (le_max_right ..))
    · exact (hB i j).trans ((le_max_left ..).trans (le_max_right ..))
    · exact (hA j).trans (le_max_left ..)
  have hPrime (i : SlotPrime k m) : s.prime i ≤ P := by
    by_cases hm : m = 0
    · subst m
      rcases i with ⟨⟨_,_,j⟩,_⟩ | ⟨_,j,_⟩
      · exact j.elim0
      · exact j.elim0
    · exact (hQ i).trans (by
        simp only [P,assemblyPrimeCap,ite_eq_right hm]
        exact (le_max_right ..).trans (le_max_right ..))
  have hb : slotBasePrimeCap ≤ P := (le_max_left ..).trans (le_max_right ..)
  have hP : 3 < P := (show 3 < 4 by decide).trans_le (le_max_left ..)
  dsimp only
  unfold compileSlotWith
  rw [rankedSlotOrders_eq s hs]
  simpa only [P,Q,scaledCubeCount,List.length_cons,Nat.div_div_eq_div_mul,Nat.mul_comm 35] using
    s.numericalSlotPolycube hn hcap hs hwm (s.primeBound hb hPrime) hP hA hB hR (s.quotientReady hs T w)

theorem compileSlotWith_narrowVolume (T : LeanWang.TileSet) {k m w : ℕ}
    (hn : 0 < T.length) (hwm : w ≤ m) (hcap : T.length ≤ (slotRadix m w)^k) :
    let nr := rankedSlotOrders k m
    let Q := slotPrimeCap k m
    let P := assemblyPrimeCap m Q
    let X := slotStackTestCap P (numericalSlotTests T nr.1 k m w).length.succ
    let U := compileSlotWith T k m w
    U ≠ [] ∧ FaceConnected U ∧ (LeanWang.TilesPlane T ↔ TranslationTiling.Tiles U) ∧
      scaledCubeCount U ≤ rectangularVolumeCap (fun j => (slotAssemblyRadii k m w).getD j 0) nr.2 (nr.1 / 35 / nr.2)
        (reservedPrimeCapWith true X P) := by
  obtain ⟨hne,hc,ht,hv⟩ := compileSlotWith_volume T hn hwm hcap
  refine ⟨hne,hc,ht,?_⟩
  exact hv.trans ((min_le_left ..).trans_eq (by dsimp only; rw [Nat.div_div_eq_div_mul,
    Nat.div_div_eq_div_mul, Nat.mul_comm 35]))

/-- In the width-one layout, the sparse frame can use the bound on its
exceptional jumps instead of the full interval of vertical displacements. -/
theorem compileSlotWith_sparseVolumeScaled (T : LeanWang.TileSet) {k : ℕ} (d : ℕ) (hd : 1 ≤ d)
    (hn : 0<T.length) (hcap : T.length≤3^k)
    (hframe : sparseFrameOverhead
      (Rails.RectangularStrips.tightCountCap (fun j => (slotAssemblyRadii k 1 1).getD j 0))
      (55*(numericalSlotLows k 1).sum+7) ≤ d*(rankedSlotOrders k 1).2) :
    let nr := rankedSlotOrders k 1
    let P := assemblyPrimeCap 1 (slotPrimeCap k 1)
    let X := slotStackTestCap P (numericalSlotTests T nr.1 k 1 1).length.succ
    scaledCubeCount (compileSlotWith T k 1 1) ≤
      294120*d*(nr.1/35)*reservedPrimeCapWith true X P := by
  let nr := rankedSlotOrders k 1
  let P := assemblyPrimeCap 1 (slotPrimeCap k 1)
  let X := slotStackTestCap P (numericalSlotTests T nr.1 k 1 1).length.succ
  let H := slotAssemblyRadii k 1 1
  let L := numericalKernel nr.1 nr.2 :: numericalSlotTests T nr.1 k 1 1
  let z : GuardedAssemblyBySlopeData := (((nr.1,P,X),nr.2,H),L)
  let S := 55*(numericalSlotLows k 1).sum+7
  obtain ⟨s,hs,hA,hB,hR⟩ := exists_ranked_parameters k 1
  have hQs (i : SlotPrime k 1) : s.prime i ≤ P := by
    have hQ : slotPrimeCap k 1 ≤ P := by
      unfold P assemblyPrimeCap slotStackPrimeCap
      simp only [show (1:ℕ)≠0 by decide,ite_false]
      exact (le_max_right ..).trans (le_max_right ..)
    apply le_trans _ hQ
    rcases i with ⟨i,_|j⟩|j
    · exact (hR i).trans ((le_max_right ..).trans (le_max_right ..))
    · exact (hB i j).trans ((le_max_left ..).trans (le_max_right ..))
    · exact (hA j).trans (le_max_left ..)
  have hprime := s.primeBound
    (show slotBasePrimeCap≤P from (le_max_left ..).trans (le_max_right ..)) hQs
  have hj : (sparseJumps (quotientArgs z)).toFinset.card≤S := by
    have he : nr = (order s.layout,s.period) := rankedSlotOrders_eq s hs
    have hX : 2313≤X := le_max_left ..
    have hroot : P.sqrt+1≤X := (le_max_left ..).trans (le_max_right ..)
    have hl : (numericalSlotTests T (order s.layout) k 1 1).length.succ≤X :=
      (by rw [← show nr.1 = order s.layout from congrArg Prod.fst he]
          exact (le_max_right ..).trans (le_max_right ..))
    have h := widthOne_jumps_le s hs T (H:=H) hX hroot hl hprime
    simpa only [z,L,he] using h
  have hv := (compileSlotWith_volume T hn (by decide : 1≤1)
    (show T.length≤(slotRadix 1 1)^k from hcap)).2.2.2
  change scaledCubeCount _ ≤ seedBestVolume z (nr.1/nr.2) at hv
  have hb : scaledCubeCount (compileSlotWith T k 1 1) ≤ discardedOrder*sparseAssemblyVolume z (nr.1/nr.2) :=
    hv.trans (min_le_right ..)
  apply hb.trans
  let M := nr.1/nr.2/(35*discardedOrder)
  let q := reservedPrimeCapWith true X P
  change discardedOrder*sparseVolumeCap H nr.2 M q (sparseJumps (quotientArgs z)).toFinset.card ≤ _
  have hM : discardedOrder*(M*nr.2)≤nr.1/35 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<35)).mpr
    dsimp only [M]
    rw [Nat.div_div_eq_div_mul]
    calc
      _ = nr.1/(nr.2*(35*discardedOrder))*(nr.2*(35*discardedOrder)) := by ring
      _ ≤ _ := Nat.div_mul_le_self ..
  calc
    _ ≤ discardedOrder*sparseVolumeCap H nr.2 M q S :=
      Nat.mul_le_mul_left _ (sparseVolumeCap_mono le_rfl hj)
    _ ≤ discardedOrder*sparseVolumeCap H (d*nr.2) M q S := by
      have hle : nr.2 ≤ d*nr.2 := Nat.le_mul_of_pos_left _ hd
      unfold sparseVolumeCap Rails.SparsePalette.sparseFrameCap RectangularLattice.height
      gcongr
    _ ≤ discardedOrder*(294120*(M*(d*nr.2))*q) :=
      Nat.mul_le_mul_left _ (sparseVolumeCap_linear hframe)
    _ = 294120*d*(discardedOrder*(M*nr.2))*q := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM)

theorem compileSlotWith_sparseVolume (T : LeanWang.TileSet) {k : ℕ}
    (hn : 0<T.length) (hcap : T.length≤3^k)
    (hframe : sparseFrameOverhead
      (Rails.RectangularStrips.tightCountCap (fun j => (slotAssemblyRadii k 1 1).getD j 0))
      (55*(numericalSlotLows k 1).sum+7) ≤ (rankedSlotOrders k 1).2) :
    let nr := rankedSlotOrders k 1
    let P := assemblyPrimeCap 1 (slotPrimeCap k 1)
    let X := slotStackTestCap P (numericalSlotTests T nr.1 k 1 1).length.succ
    scaledCubeCount (compileSlotWith T k 1 1) ≤
      294120*(nr.1/35)*reservedPrimeCapWith true X P := by
  simpa only [mul_one] using compileSlotWith_sparseVolumeScaled T (k:=k) 1 le_rfl hn hcap
    (by simpa only [one_mul] using hframe)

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


private theorem sparse_emptyWord_bound (T : LeanWang.TileSet)
    :
    let N := ArithmeticMarkers.CommonEight.fullOrder
    let R := ArithmeticMarkers.CommonEight.period
    let L := numericalKernel N R :: numericalSlotTests T N 0 0 0
    let X := slotStackTestCap slotBasePrimeCap L.length
    let z : GuardedAssemblyBySlopeData := (((N,slotBasePrimeCap,X),R,slotAssemblyRadii 0 0 0),L)
    sparseAssemblyVolume z (N/R)≤2^604 := by
  classical
  let N := ArithmeticMarkers.CommonEight.fullOrder
  let R := ArithmeticMarkers.CommonEight.period
  let L := numericalKernel N R :: numericalSlotTests T N 0 0 0
  let P := slotBasePrimeCap
  let X := slotStackTestCap P L.length
  let H := slotAssemblyRadii 0 0 0
  let z : GuardedAssemblyBySlopeData := (((N,P,X),R,H),L)
  let M := seedQuotientOrder N
  let d := sparseReserveData (quotientArgs z)
  let c := reservedPartitionWith true d
  have hM : 0<M := by decide +kernel
  have hN : 0<N := by decide +kernel
  have hMd : M∣N := by decide +kernel
  have hPr : PrimeBound N P := by
    change PrimeBound ArithmeticMarkers.CommonEight.fullOrder slotBasePrimeCap
    rw [← ArithmeticMarkers.CommonEight.order_eq]
    exact ArithmeticMarkers.CommonEight.prime_bound
  have hPr' : PrimeBound M P := by
    intro p hp
    have hle := Nat.le_of_dvd hN hMd
    rcases hPr p (List.mem_range.mpr ((List.mem_range.mp hp).trans_le (Nat.succ_le_succ hle))) with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl fun hh => h (hh.trans hMd))
    · exact Or.inr (Or.inr h)
  have hlen : 0<L.length := by simp [L]
  have hX : 2313≤X := le_max_left ..
  have hsX : L.length≤X := (le_max_right ..).trans (le_max_right ..)
  have hroot : P.sqrt+1≤X := (le_max_left ..).trans (le_max_right ..)
  have hP₁ : P≤X^2 := (Nat.lt_succ_sqrt' P).le.trans (Nat.pow_le_pow_left hroot _)
  have hP₂ : P+3≤2*X^2 := by nlinarith
  have hlog : 5≤Stacking.differenceLog X := by
    unfold Stacking.differenceLog
    have ht := (Nat.le_log_iff_pow_le (by decide : 1<2) (by omega : 2*X≠0)).mpr
      (show 2^4≤2*X by omega)
    omega
  have hready : ReserveReady d :=
    ⟨⟨hM,by change L.length-1+1≤X; omega,hP₁,hPr'⟩,
      by change 0<L.length-1+1; omega,hlog,hP₂⟩
  obtain ⟨hc,hcop,_,_⟩ := reservedPartitionWith_prime_spec true d hready
  let r := ArithmeticMarkers.CommonEight.layout.lowSize
  have hr : ∀ i, 0<r i := by decide +kernel
  have hcop' : Pairwise (fun i j => (r i).Coprime (r j)) := by
    unfold Pairwise
    decide +kernel
  have hprod : (∏ i, r i)=R := ArithmeticMarkers.CommonEight.period_eq
  have hj :
      (sparseJumps (quotientArgs z)).toFinset.card≤55*(∑ i, r i)+7 := by
    have hm : ∀ f∈(sparseStack (quotientArgs z)).2, f.1≠0 → Rails.SparseResidues.OnlyOne r f.2 := by
      intro f hf hf'
      obtain ⟨i,hi⟩ := emptyWord_shear_sparse T hc hcop hf hf'
      exact ⟨i,fun j hj => Int.natCast_dvd_natCast.mpr (hi j hj)⟩
    have hsub := RectangularLattice.observedJumps_subset r hr hcop' (sparseStack (quotientArgs z)).2 hm
    rw [hprod] at hsub
    exact (Finset.card_le_card hsub).trans (Rails.SparseResidues.exceptional_card r hr)
  have hXmax : X≤2313 := by
    unfold X slotStackTestCap
    have hsqrt : P.sqrt+1≤2313 :=
      (Nat.add_le_add_right (Nat.sqrt_le_self P) 1).trans (by decide)
    exact max_le (by decide) (max_le hsqrt (numericalSlotTests_length_emptyWord T N))
  have hprime : reservedPrimeCapWith true X P≤54503563 :=
    reservedPrimeCap_four_grid (by rw [Nat.prime_def_minFac]; decide +kernel)
      (by decide) (hXmax.trans (by decide)) (by decide) (by
        unfold Stacking.GridFits Stacking.reserveCount Stacking.gridWidth
        decide +kernel)
  change sparseVolumeCap H R (N/R/(35*discardedOrder))
    (reservedPrimeCapWith true X P) (sparseJumps (quotientArgs z)).toFinset.card≤_
  have hmono : ∀ {p q j s}, p≤q → j≤s →
      sparseVolumeCap H R (N/R/(35*discardedOrder)) p j≤
        sparseVolumeCap H R (N/R/(35*discardedOrder)) q s := by
    intro p q j s hp hs
    unfold sparseVolumeCap Rails.SparsePalette.sparseFrameCap
    gcongr
  apply (hmono hprime hj).trans
  have hH : H = ArithmeticMarkers.CommonEight.radii := by
    simp only [H,slotAssemblyRadii,Nat.zero_min,pow_zero]
    decide
  have hR : R = 1264832627798688167402056098755191 := by decide +kernel
  have hMass : N/R/(35*discardedOrder) =
    344116354496987990113427530277428543527970119663753672409952034776637960434496841957889480102728842843631543581954234419193442448730 := by
    decide +kernel
  have hSize : 55*(∑ i, r i)+7=292607 := by
    rw [← List.sum_ofFn]
    decide +kernel
  rw [hH,hMass,hR,hSize]
  change sparseVolumeCap
    [11444328610226919, 13701946468809620, 186232454813693336, 42377849700684, 35, 14906733465215013, 35, 13104013349324529, 35, 12178159488210858, 35, 35, 35, 35, 35, 35, 35]
    1264832627798688167402056098755191
    344116354496987990113427530277428543527970119663753672409952034776637960434496841957889480102728842843631543581954234419193442448730
    54503563 292607 ≤ 2^604
  decide +kernel

theorem compileSlotWith_emptyWord (T : LeanWang.TileSet) (hn : T.length = 1) :
    let U := compileSlotWith T 0 0 0
    U ≠ [] ∧ FaceConnected U ∧ (LeanWang.TilesPlane T ↔ TranslationTiling.Tiles U) ∧
      U.length ≤ 2^604 := by
  obtain ⟨hne,hcon,hiff,hvol⟩ := compileSlotWith_volume T (k := 0) (m := 0) (w := 0)
    (by omega) (by decide) (by simp [hn])
  refine ⟨hne,hcon,hiff,?_⟩
  apply Nat.le_of_mul_le_mul_left _ discardedOrder_pos
  apply hvol.trans
  apply (min_le_right ..).trans
  apply Nat.mul_le_mul_left
  rw [rankedSlotOrders_zero]
  exact sparse_emptyWord_bound T

end
end TranslationTiling.FiniteCompiler.Packed.CommonEight
