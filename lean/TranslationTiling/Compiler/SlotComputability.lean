import TranslationTiling.FiniteCompiler.Effective.SlotQuotient
import TranslationTiling.FiniteCompiler.Effective.SlotNumericalDeck
import TranslationTiling.Compiler.SlotLogBound
import TranslationTiling.FiniteCompiler.Effective.SlotSmallPrimeCertificates
import Mathlib.Data.List.NodupEquivFin

namespace TranslationTiling.Compiler.Size

open FiniteCompiler FiniteCompiler.Packed FiniteCompiler.Packed.SlotParameters
open FiniteCompiler.SharedCoordinates FiniteCompiler.Effective Compiler.Effective
open Compiler.StripLift
open scoped BigOperators

noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 2500000
attribute [local irreducible] slotSearchCap slotPrimeAt

def assemblyPrimeCap (m Q : ℕ) : ℕ :=
  slotStackPrimeCap (if m = 0 then 0 else Q)

/-- The same numerical compiler is used at every positive input length. -/
def compileSlotWith (T : LeanWang.TileSet) (k m w : ℕ) : Tile 3 :=
  let nr := rankedSlotOrders k m
  let Q := slotPrimeCap k m
  let P := assemblyPrimeCap m Q
  let L := numericalKernel nr.1 nr.2 :: numericalSlotTests T nr.1 k m w
  seedQuotientAssembly (((nr.1,P,slotStackTestCap P L.length),nr.2,slotAssemblyRadii k m w),L)

/-- Wider constant-weight digits absorb the rounding loss in the exponent. -/
def wideSlotLength (n : ℕ) : ℕ :=
  let b := Nat.log 2 (Nat.log 2 n)
  max 1 (b * Nat.log 2 b / 4)

private theorem wideSlotLength_primrec : Primrec wideSlotLength := by
  unfold wideSlotLength
  have h := natLog_primrec 2 (by decide)
  fun_prop

private def slotDimensions (n : ℕ) : ℕ × ℕ × ℕ :=
  if n ≤ 1 then (0,0,0) else if n ≤ 27 then (if n ≤ 3 then 1 else if n ≤ 9 then 2 else 3,1,1) else
    let t := wideSlotLength n
    (slotPackedDigits n t,4*t,3*t)

def compileSlot (T : LeanWang.TileSet) : Tile 3 :=
  let p := slotDimensions T.length
  compileSlotWith T p.1 p.2.1 p.2.2

theorem compileSlot_wide (T : LeanWang.TileSet) (h : 28 ≤ T.length) :
    compileSlot T = compileSlotWith T (slotPackedDigits T.length (wideSlotLength T.length))
      (4*wideSlotLength T.length) (3*wideSlotLength T.length) := by
  simp only [compileSlot,slotDimensions,ite_eq_right (by omega : ¬ T.length ≤ 1),
    ite_eq_right (by omega : ¬ T.length ≤ 27)]

private theorem slotPrimeCap_primrec : Primrec (fun z : ℕ × ℕ => slotPrimeCap z.1 z.2) := by
  have h : Primrec (fun _ : ℕ × ℕ => order ArithmeticMarkers.Grouped.layout) := Primrec.const _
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
    have hwide : Primrec (fun z : SlotInput => ArithmeticMarkers.Grouped.radii.map (fun x => max x (A z))) :=
      Primrec.list_map (Primrec.const ArithmeticMarkers.Grouped.radii) hm
    change Primrec (fun z : SlotInput => if z.2.1 = 2 ∧ z.2.2.1 = 1 ∧ z.2.2.2 = 1
      then twoDigitStripRadii else ArithmeticMarkers.Grouped.radii.map (fun x => max x (A z)))
    exact Primrec.ite (by fun_prop) (Primrec.const _) hwide
  let data (z : SlotInput) : GuardedAssemblyBySlopeData := ((((nr z).1,P z,X z),(nr z).2,H z),L z)
  have hdata : Primrec data :=
    (((Primrec.fst.comp hn).pair (hP.pair hX)).pair ((Primrec.snd.comp hn).pair hH)).pair hL
  exact (seedQuotientAssembly_computable.comp hdata.to_comp).of_eq (by intro z; rfl)

theorem compileSlot_computable : Computable compileSlot := by
  let t (T : LeanWang.TileSet) := wideSlotLength T.length
  have ht : Primrec t := wideSlotLength_primrec.comp Primrec.list_length
  have hk := slotPackedDigits_primrec.comp (Primrec.list_length.pair ht)
  have hm := Primrec.nat_mul.comp (Primrec.const 4) ht
  have hw := Primrec.nat_mul.comp (Primrec.const 3) ht
  have hsmall : Primrec (fun T : LeanWang.TileSet => (if T.length ≤ 3 then 1 else if T.length ≤ 9 then 2 else 3,1,1)) := by
    fun_prop
  have hdim : Primrec (fun T : LeanWang.TileSet => slotDimensions T.length) :=
    Primrec.ite (by fun_prop) (Primrec.const _)
      (Primrec.ite (by fun_prop) hsmall (hk.pair (hm.pair hw)))
  exact (compileSlotWith_computable.comp (Primrec.id.pair hdim).to_comp).of_eq
    (by intro T; rfl)

private theorem arithmeticBaseline_length_exact : slotArithmeticTestCap = 422 :=
  rfl

private theorem emptyWord_volume :
    let nr := rankedSlotOrders 0 0
    rectangularVolumeCap (fun j => (slotAssemblyRadii 0 0 0).getD j 0) nr.2 (nr.1 / 35 / nr.2)
      82920961 ≤ discardedOrder*2^1075 := by
  dsimp only
  rw [rankedSlotOrders_zero,show slotAssemblyRadii 0 0 0 = ArithmeticMarkers.Grouped.radii by
    simp only [slotAssemblyRadii, Nat.zero_min, pow_zero]
    decide]
  decide +kernel

private theorem compileSlotWith_narrowVolume (T : LeanWang.TileSet) {k m w : ℕ}
    (hn : 0 < T.length) (hwm : w ≤ m) (hcap : T.length ≤ (slotRadix m w)^k) :
    let nr := rankedSlotOrders k m
    let Q := slotPrimeCap k m
    let P := assemblyPrimeCap m Q
    let X := slotStackTestCap P (numericalSlotTests T nr.1 k m w).length.succ
    let U := compileSlotWith T k m w
    U ≠ [] ∧ FaceConnected U ∧ (LeanWang.TilesPlane T ↔ TranslationTiling.Tiles U) ∧
      scaledCubeCount U ≤ rectangularVolumeCap (fun j => (slotAssemblyRadii k m w).getD j 0) nr.2 (nr.1 / 35 / nr.2)
        (reservedPrimeCapWith true X P) := by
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

private theorem compileSlotWith_volume (T : LeanWang.TileSet) {k m w : ℕ}
    (hn : 0 < T.length) (hwm : w ≤ m) (hcap : T.length ≤ (slotRadix m w)^k) :
    let nr := rankedSlotOrders k m
    let Q := slotPrimeCap k m
    let P := assemblyPrimeCap m Q
    let X := slotStackTestCap P (numericalSlotTests T nr.1 k m w).length.succ
    let U := compileSlotWith T k m w
    U ≠ [] ∧ FaceConnected U ∧ (LeanWang.TilesPlane T ↔ TranslationTiling.Tiles U) ∧
      scaledCubeCount U ≤ reservedVolumeCap 35 (fun j => (slotAssemblyRadii k m w).getD j 0) nr.2 (nr.1 / 35 / nr.2)
        (reservedPrimeCap X P) := by
  obtain ⟨hne,hc,he,hv⟩ := compileSlotWith_narrowVolume T hn hwm hcap
  exact ⟨hne,hc,he,((((hv.trans (rectangularVolumeCap_mono (reservedPrimeCap_four_le _ _))).trans
    (rectangularVolumeCap_le _ _ _ _)).trans (shearVolumeCap_le _ _ _ _)).trans (min_le_left ..)).trans (narrowVolumeCap_le 35 _ _ _ _)⟩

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

private theorem countCapAt_mono {H H' : ℕ → ℕ} (h : ∀ j < 17, H j ≤ H' j) :
    Rails.Strips.countCapAt 35 H ≤ Rails.Strips.countCapAt 35 H' := by
  unfold Rails.Strips.countCapAt
  apply listSumMap_le
  intro j hj
  unfold Rails.Strips.radius
  gcongr
  exact h j (List.mem_range.mp hj)

private theorem uniformSlotVolume (k m w R J L : ℕ) :
    reservedVolumeCap 35 (fun j => (slotAssemblyRadii k m w).getD j 0) R J L ≤
      reservedVolumeCap 35 (fun _ => slotAssemblyRadius k m w) R J L := by
  have h := countCapAt_mono (fun j hj => slotAssemblyRadii_le (k := k) (m := m) (w := w) hj)
  unfold reservedVolumeCap
  dsimp only
  gcongr

def slotRefinedEstimate (k m w : ℕ) :=
  let A := fallbackCap m
  let B := markerCap k m
  let C := SlotParameters.lowCap k m
  let N := order ArithmeticMarkers.Grouped.layout * ((C^2*B^3)^(2*k*m) * A^(4*m))
  let P := slotStackPrimeCap (slotPrimeCap k m)
  let X := stackTestCap P (slotDeckCap k m ((slotRadix m w)^k))
  10^35*N*X^3*(slotAssemblyRadius k m w+1)^2

def slotSharpEstimate (k m w : ℕ) :=
  let A := fallbackCap m
  let B := markerCap k m
  let C := SlotParameters.lowCap k m
  let N := (order ArithmeticMarkers.Grouped.layout / 35) * ((C^2*B^3)^(2*k*m) * A^(4*m))
  let P := slotStackPrimeCap (slotPrimeCap k m)
  let X := stackTestCap P (slotDeckCap k m ((slotRadix m w)^k))
  10^32*N*reservedCap X P*(slotAssemblyRadius k m w+1)^2

private theorem normalizedOrder_le {k m : ℕ} (s : SlotParameters k m) {A B C : ℕ}
    (ha : ∀ i, s.fallback i ≤ A) (hb : ∀ i j, s.marker i j ≤ B) (hc : ∀ i, s.low i ≤ C) :
    order s.layout / 35 ≤ (order ArithmeticMarkers.Grouped.layout / 35) * ((C^2*B^3)^(2*k*m) * A^(4*m)) := by
  have hd : 35 ∣ order ArithmeticMarkers.Grouped.layout := by rw [ArithmeticMarkers.Grouped.order_eq]; decide +kernel
  exact (Nat.div_le_div_right (s.order_le_factors ha hc hb)).trans_eq (by
    rw [Nat.mul_comm (order ArithmeticMarkers.Grouped.layout),Nat.mul_div_assoc _ hd,Nat.mul_comm])

theorem compileSlotWith_sharp (T : LeanWang.TileSet) {k m w : ℕ}
    (hn : 0 < T.length) (hm : 0 < m) (hwm : w ≤ m) (hcap : T.length ≤ (slotRadix m w)^k) :
    let U := compileSlotWith T k m w
    U ≠ [] ∧ FaceConnected U ∧ (LeanWang.TilesPlane T ↔ TranslationTiling.Tiles U) ∧
      scaledCubeCount U ≤ slotSharpEstimate k m w := by
  obtain ⟨hne,hconn,hiff,hvol⟩ := compileSlotWith_volume T hn hwm hcap
  refine ⟨hne,hconn,hiff,?_⟩
  obtain ⟨s,hs,hA,hB,hC⟩ := exists_ranked_parameters k m
  rw [rankedSlotOrders_eq s hs] at hvol
  let N := order s.layout
  let H := slotAssemblyRadius k m w
  let P := slotStackPrimeCap (slotPrimeCap k m)
  let count := (numericalSlotTests T N k m w).length.succ
  let X := stackTestCap P (slotDeckCap k m ((slotRadix m w)^k))
  have hP : 3 < P := (by decide : 3 < 4).trans_le (le_max_left ..)
  have hX : slotStackTestCap P count ≤ X :=
    (slotStackTestCap_le (by omega : 1 < P)).trans
      (max_le_max_left _ (max_le_max_left _ (numericalSlotTests_length T N k m w)))
  have hV := slotVolume_le H s.period (N/35/s.period) (N/35)
    (reservedCap (slotStackTestCap P count) P) s.period_pos (Nat.div_mul_le_self ..)
  have hN := normalizedOrder_le s hA hB hC
  have hL := reservedCap_mono P hX
  simp only [assemblyPrimeCap,ite_eq_right hm.ne'] at hvol
  apply hvol.trans ((reservedVolumeCap_mono (reservedPrimeCap_le_reservedCap _ _)).trans
    ((uniformSlotVolume k m w _ _ _).trans (hV.trans ?_)))
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hN) hL)

theorem compileSlotWith_correct (T : LeanWang.TileSet) {k m w : ℕ}
    (hn : 0 < T.length) (hm : 0 < m) (hwm : w ≤ m) (hcap : T.length ≤ (slotRadix m w)^k) :
    let U := compileSlotWith T k m w
    U ≠ [] ∧ FaceConnected U ∧ (LeanWang.TilesPlane T ↔ TranslationTiling.Tiles U) ∧
      scaledCubeCount U ≤ slotRefinedEstimate k m w := by
  obtain ⟨hne,hconn,hiff,hvol⟩ := compileSlotWith_sharp T hn hm hwm hcap
  refine ⟨hne,hconn,hiff,hvol.trans ?_⟩
  let P := slotStackPrimeCap (slotPrimeCap k m)
  let X := stackTestCap P (slotDeckCap k m ((slotRadix m w)^k))
  have hXpos : 1 ≤ X := (by decide : 1 ≤ 2313).trans (le_max_left ..)
  have hPX : P ≤ X := (le_max_left ..).trans (le_max_right ..)
  have hL := slotStack_le X P hXpos hPX
  unfold slotSharpEstimate
  unfold slotRefinedEstimate
  calc
    _ ≤ 10^32*_*(128*X^3)*(slotAssemblyRadius k m w+1)^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hL)
    _ ≤ _ := by
      dsimp only
      have h : order ArithmeticMarkers.Grouped.layout / 35 ≤ order ArithmeticMarkers.Grouped.layout :=
        Nat.div_le_self _ _
      calc
        _ = (128*10^32)*((order ArithmeticMarkers.Grouped.layout / 35) *
            ((SlotParameters.lowCap k m^2*markerCap k m^3)^(2*k*m)*fallbackCap m^(4*m))) *
            X^3*(slotAssemblyRadius k m w+1)^2 := by ring
        _ ≤ _ := by gcongr <;> decide

/-- Bound the volume using the linear shell estimate and separate prime caps. -/
def slotShortEstimate (k m w : ℕ) : ℕ :=
  let A := fallbackCap m
  let B := markerCap k m
  let C := SlotParameters.lowCap k m
  let N := 2^983 * ((C^2*B^3)^(2*k*m) * A^(4*m))
  let P := assemblyPrimeCap m (slotPrimeCap k m)
  let X := slotStackTestCap P (slotDeckCap k m ((slotRadix m w)^k))
  mssPieceCap*N*(reservedCap X P)*216*4222*(4*Rails.Strips.countCapAt 35
    (fun _ => slotAssemblyRadius k m w)+1)

/-- The fixed frame contributes at least `2^187` to the period, and every
added Wang row contributes a low prime of at least eleven. -/
def slotPeriodLowerBound (k m : ℕ) : ℕ := 2^187 * 11^(2*k*m)

private theorem slotPeriodLowerBound_le {k m : ℕ} (s : SlotParameters k m) :
    slotPeriodLowerBound k m ≤ s.period := by
  have hbase : 2^187 ≤ ArithmeticMarkers.Grouped.period := by decide +kernel
  have hlow (i : WangSlot k m) : 11 ≤ s.low i := by
    by_contra! h
    have hc : (s.low i).Coprime ArithmeticMarkers.Grouped.fullOrder := by
      rw [← ArithmeticMarkers.Grouped.order_eq]
      exact s.coprime_arithmetic (.inl (i,none))
    have hp : (s.low i).Prime := s.prime_isPrime (.inl (i,none))
    exact (by decide +kernel : ∀ p : Fin 11,
      p.val.Prime → ¬ p.val.Coprime ArithmeticMarkers.Grouped.fullOrder) ⟨s.low i,h⟩ hp hc
  have hcnt : Fintype.card (WangSlot k m) = 2*k*m := by simp [WangSlot,Nat.mul_assoc]
  have hmul : 11^(2*k*m) ≤ ∏ i : WangSlot k m, s.low i := by
    rw [← hcnt,← Finset.card_univ,← Finset.prod_const]
    exact Finset.prod_le_prod (fun i _ => hlow i)
  have he : s.period = ArithmeticMarkers.Grouped.period * ∏ i : WangSlot k m, s.low i := by
    rw [← ArithmeticMarkers.Grouped.period_eq]
    simp only [period,Fintype.prod_sum_type,layout,Finset.prod_const,one_pow,mul_one]
    rfl
  rw [slotPeriodLowerBound,he]
  exact Nat.mul_le_mul hbase hmul

theorem compileSlotWith_short (T : LeanWang.TileSet) {k m w : ℕ}
    (hn : 0 < T.length) (hwm : w ≤ m) (hcap : T.length ≤ (slotRadix m w)^k)
    (hH : 4*Rails.Strips.countCapAt 35 (fun _ => slotAssemblyRadius k m w)+4229 ≤ slotPeriodLowerBound k m) :
    scaledCubeCount (compileSlotWith T k m w) ≤ slotShortEstimate k m w := by
  obtain ⟨s,hs,hA,hB,hC⟩ := exists_ranked_parameters k m
  have he := rankedSlotOrders_eq s hs
  have hR := slotPeriodLowerBound_le s
  have hbase : order ArithmeticMarkers.Grouped.layout / 35 ≤ 2^983 := by
    rw [ArithmeticMarkers.Grouped.order_eq]
    exact ArithmeticMarkers.Grouped.fixed_bounds.2
  have hN := (normalizedOrder_le s hA hB hC).trans (Nat.mul_le_mul_right _ hbase)
  let P := assemblyPrimeCap m (slotPrimeCap k m)
  let X := slotStackTestCap P ((numericalSlotTests T (order s.layout) k m w).length.succ)
  let X' := slotStackTestCap P (slotDeckCap k m ((slotRadix m w)^k))
  have hX : X ≤ X' := max_le_max_left _ (max_le_max_left _ (numericalSlotTests_length T _ k m w))
  have hv := (compileSlotWith_volume T hn hwm hcap).2.2.2
  rw [he] at hv
  apply hv.trans ((reservedVolumeCap_mono (reservedPrimeCap_le_reservedCap _ _)).trans
    ((uniformSlotVolume k m w _ _ _).trans
      ((slotVolume_linear_le _ _ _ _ _ (Nat.div_mul_le_self _ _) (hH.trans hR)).trans ?_)))
  unfold slotShortEstimate
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hN) (reservedCap_mono P hX))))

set_option maxHeartbeats 8000000 in
/-- A singleton alphabet uses the empty word. The Sudoku masks, arithmetic
guards, and final geometric assembly are still those of the slot compiler. -/
theorem compileSlotWith_emptyWord (T : LeanWang.TileSet) (hn : T.length = 1) :
    let U := compileSlotWith T 0 0 0
    U ≠ [] ∧ FaceConnected U ∧ (LeanWang.TilesPlane T ↔ TranslationTiling.Tiles U) ∧
      U.length ≤ 2^1075 := by
  obtain ⟨hne,hcon,hiff,hvol⟩ := compileSlotWith_narrowVolume T (k := 0) (m := 0) (w := 0)
    (by omega) (by decide) (by simp [hn])
  refine ⟨hne,hcon,hiff,?_⟩
  let nr := rankedSlotOrders 0 0
  let P := assemblyPrimeCap 0 (slotPrimeCap 0 0)
  have hP : P = slotBasePrimeCap := rfl
  let X := slotStackTestCap P (numericalSlotTests T nr.1 0 0 0).length.succ
  have hXmax : X ≤ 2876 := by
    unfold X slotStackTestCap
    have hsqrt : P.sqrt+1≤2876 := by
      rw [hP]
      exact (Nat.add_le_add_right (Nat.sqrt_le_self slotBasePrimeCap) 1).trans (by decide)
    exact max_le (by decide) (max_le hsqrt (numericalSlotTests_length_emptyWord T nr.1))
  have hprime : reservedPrimeCapWith true X P ≤ 82920961 :=
    reservedPrimeCap_four_small (hXmax.trans (by decide)) (by rw [hP]; decide)
  apply Nat.le_of_mul_le_mul_left _ discardedOrder_pos
  exact hvol.trans ((rectangularVolumeCap_mono hprime).trans emptyWord_volume)

private theorem compileSlot_twoOrThree_volume (T : LeanWang.TileSet) (hlo : 2 ≤ T.length)
    (hhi : T.length ≤ 3) :
    let nr := rankedSlotOrders 1 1
    scaledCubeCount (compileSlot T) ≤ rectangularVolumeCap (fun j => (slotAssemblyRadii 1 1 1).getD j 0)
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
  simpa only [compileSlot,slotDimensions,ite_eq_right (by omega : ¬ T.length ≤ 1),
    ite_eq_left (show T.length ≤ 27 by omega),ite_eq_left hhi] using hvol

theorem compileSlot_twoOrThree_pow (T : LeanWang.TileSet) (hlo : 2 ≤ T.length) (hhi : T.length ≤ 3) :
    scaledCubeCount (compileSlot T)^20 ≤ 2^29440 :=
  (Nat.pow_le_pow_left (compileSlot_twoOrThree_volume T hlo hhi) 20).trans (by decide +kernel)

private theorem length_of_scaled_le {U : Tile 3} {v : ℕ} (h : scaledCubeCount U ≤ v) :
    U.length ≤ v / discardedOrder :=
  (Nat.le_div_iff_mul_le discardedOrder_pos).mpr ((Nat.mul_comm U.length discardedOrder).le.trans h)

theorem compileSlot_twoOrThree_raw (T : LeanWang.TileSet) (hlo : 2 ≤ T.length) (hhi : T.length ≤ 3) :
    (compileSlot T).length^100 ≤ 2^122227 :=
  (Nat.pow_le_pow_left (length_of_scaled_le (compileSlot_twoOrThree_volume T hlo hhi)) 100).trans
    (by decide +kernel)

private theorem compileSlot_twoDigit_volume (T : LeanWang.TileSet)
    (hlo : 4 ≤ T.length) (hhi : T.length ≤ 9) {count q : ℕ}
    (hcount : (numericalSlotTests T (rankedSlotOrders 2 1).1 2 1 1).length.succ ≤ count)
    (hq : q.Prime)
    (hM : reservedPrimeThreshold (slotStackTestCap 5793952 count) 5793952 < q) :
    let nr := rankedSlotOrders 2 1
    scaledCubeCount (compileSlot T) ≤ rectangularVolumeCap (fun j => (slotAssemblyRadii 2 1 1).getD j 0)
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
  simpa only [compileSlot,slotDimensions,ite_eq_right (by omega : ¬ T.length ≤ 1),
    ite_eq_left (show T.length ≤ 27 by omega),ite_eq_right (by omega : ¬ T.length ≤ 3),
    ite_eq_left hhi] using hvol

theorem compileSlot_four_pow (T : LeanWang.TileSet) (hn : T.length = 4) :
    scaledCubeCount (compileSlot T) ^ 200 ≤ 2^316600 := by
  have hp : Nat.Prime 10650360373 := by
    rw [Nat.prime_def_minFac]
    decide +kernel
  have hv := compileSlot_twoDigit_volume T (by omega) (by omega)
    (numericalSlotTests_length_four T _ hn) hp
    (by simp only [slotDeckCap,arithmeticBaseline_length_exact]; decide +kernel)
  exact (Nat.pow_le_pow_left hv 200).trans (by decide +kernel)

theorem compileSlot_four_raw (T : LeanWang.TileSet) (hn : T.length = 4) :
    (compileSlot T).length^100 ≤ 2^133392 := by
  have hp : Nat.Prime 10650360373 := by
    rw [Nat.prime_def_minFac]
    decide +kernel
  have hv := compileSlot_twoDigit_volume T (by omega) (by omega)
    (numericalSlotTests_length_four T _ hn) hp
    (by simp only [slotDeckCap,arithmeticBaseline_length_exact]; decide +kernel)
  exact (Nat.pow_le_pow_left (length_of_scaled_le hv) 100).trans (by decide +kernel)

theorem compileSlot_fourToNine_bound (T : LeanWang.TileSet) (hlo : 4 ≤ T.length)
    (hhi : T.length ≤ 9) : scaledCubeCount (compileSlot T) ≤ 2^1350 := by
  have hp : Nat.Prime 12547704431 := by
    rw [Nat.prime_def_minFac]
    decide +kernel
  exact (compileSlot_twoDigit_volume T hlo hhi
    (numericalSlotTests_length_small T _ 2 (Or.inr rfl)) hp
    (by simp only [slotDeckCap,arithmeticBaseline_length_exact]; decide +kernel)).trans (by decide +kernel)

theorem compileSlot_fourToNine_tenth (T : LeanWang.TileSet) (hlo : 4 ≤ T.length)
    (hhi : T.length ≤ 9) : scaledCubeCount (compileSlot T) ^ 10 ≤ 2^23121 :=
  (Nat.pow_le_pow_left (compileSlot_fourToNine_bound T hlo hhi) 10).trans (by decide +kernel)

theorem compileSlot_twoOrThree (T : LeanWang.TileSet) (hlo : 2 ≤ T.length)
    (hhi : T.length ≤ 3) : scaledCubeCount (compileSlot T) ≤ 2^2198 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 20 ≠ 0)).mp
  exact (compileSlot_twoOrThree_pow T hlo hhi).trans (by decide +kernel)

theorem compileSlot_fourToNine_square (T : LeanWang.TileSet) (hlo : 4 ≤ T.length)
    (hhi : T.length ≤ 9) : scaledCubeCount (compileSlot T) ^ 2 ≤ 2^4627 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
  simpa only [← pow_mul] using
    (compileSlot_fourToNine_tenth T hlo hhi).trans
      (show (2:ℕ)^23121 ≤ (2^4627)^5 by decide +kernel)

theorem compileSlot_fourToNine (T : LeanWang.TileSet) (hlo : 4 ≤ T.length)
    (hhi : T.length ≤ 9) : scaledCubeCount (compileSlot T) ≤ 2^2316 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  exact (compileSlot_fourToNine_square T hlo hhi).trans (by decide +kernel)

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
    widthOneVolume k ≤ 2^(121*k+1130+k/6) := by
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
      scaledCubeCount U ≤ 2^(121*k+1130+k/6) := by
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
  exact ⟨hne,hconn,hiff,hvol.trans (widthOneVolumeCheck hk hk')⟩

def widthEightExponent (k : ℕ) : ℕ :=
  if k = 2 then 5392 else if k = 3 then 7500 else if k = 4 then 9500 else 11500

private theorem slotPrimeAt_le_of_sorted {t c C : ℕ} {L : List ℕ}
    (hC : slotSearchCap t c = C) (hL : L.Pairwise (· < ·))
    (hp : ∀ p ∈ L, p.Prime ∧ t < p ∧ p ≤ C) {i : ℕ} (hi : i < L.length) :
    slotPrimeAt t c i ≤ L.getD i 0 := by
  let K := slotPrimeInterval t C
  have hs : K.Pairwise (· < ·) := by
    unfold K slotPrimeInterval
    apply List.Pairwise.filter
    rw [List.pairwise_map]
    exact (List.sortedLT_range _).pairwise.imp (fun h => by omega)
  have hsub : List.Sublist L K := List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
    (List.subperm_of_subset hL.nodup (fun p hp' => mem_slotPrimeInterval.mpr (hp p hp')))
    (hL.imp (fun h => Nat.le_of_lt h)) (hs.imp (fun h => Nat.le_of_lt h))
  obtain ⟨f,hf⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.mp hsub
  have hi' : i < K.length := hi.trans_le hsub.length_le
  have hfi : f i < K.length := by
    specialize hf i
    rw [List.getElem?_eq_getElem hi,eq_comm,List.getElem?_eq_some_iff] at hf
    exact hf.choose
  have hle : K[i] ≤ K[f i] := by
    have hm : i ≤ f i := f.strictMono.id_le i
    rcases eq_or_lt_of_le hm with h | h
    · simpa only [← h] using (le_rfl : K[i] ≤ K[i])
    · exact (List.pairwise_iff_getElem.mp hs _ _ _ _ h).le
  simp only [slotPrimeAt,slotPrimePool,hC,← show K = slotPrimeInterval t C by rfl,
    List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hi',
    Option.getD_some]
  have he := hf i
  rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hfi,Option.some.injEq] at he
  exact hle.trans_eq he.symm

private theorem widthEightSmallArithmetic :
    let H := max (fourValueRadius 0) ((19270688*6208^3*3104^2)^3)
    let X := slotStackTestCap 19270688 (slotDeckCap 2 8 (20412^2))
    let S := 4*Rails.Strips.countCapAt 35 (fun _ => H)
    S+4229 ≤ slotPeriodLowerBound 2 8 ∧
      mssPieceCap*(2^4927)*(2*reservedPrimeThreshold X 19270688)*216*4222*(S+1) ≤ 2^5392 := by
  simp only [slotDeckCap,arithmeticBaseline_length_exact]
  decide +kernel

private def widthEightFallbackWitnesses : List ℕ :=
  [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113,
    2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207,
    2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281,
    2287, 2293]

private def widthEightMarkerWitnesses : List ℕ :=
  [3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191,
    3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271,
    3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347,
    3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449,
    3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527,
    3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583,
    3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671,
    3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739,
    3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833,
    3847, 3851, 3853, 3863, 3877, 3881]

private theorem widthEightFallbackCap_eq : fallbackCap 8 = 3104 := slotSearchCap_2048_32

private theorem widthEightMarkerCap_eq : separateMarkerCap 2 8 = 6208 := by
  rw [separateMarkerCap,widthEightFallbackCap_eq]
  exact slotSearchCap_3104_96

private theorem widthEightLowCap_eq : separateLowCap 2 8 = 19270688 := by
  rw [separateLowCap,widthEightFallbackCap_eq,widthEightMarkerCap_eq]
  exact slotSearchCap_19269632_32

private theorem rankedSlotOrder_le_products {k m L M F : ℕ}
    (hl : ((List.range (2*k*m)).map (rankedLowAt k m)).prod ≤ L)
    (hm : ((List.range (2*k*m)).map (fun i =>
      rankedMarkerAt k m i 0 * rankedMarkerAt k m i 1 * rankedMarkerAt k m i 2)).prod ≤ M)
    (hf : ((List.range (4*m)).map (rankedFallbackAt k m)).prod ≤ F) :
    (rankedSlotOrders k m).1 ≤ 2^1216*(L^2*M*F) := by
  have hbase : (rankedSlotOrders 0 0).1 ≤ 2^1216 := by
    rw [rankedSlotOrders_zero]
    decide +kernel
  exact Nat.mul_le_mul hbase (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hl 2) hm) hf)

private theorem listProdMap_le {l : List ℕ} {v w : ℕ → ℕ} (h : ∀ i ∈ l, v i ≤ w i) :
    (l.map v).prod ≤ (l.map w).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    exact Nat.mul_le_mul (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

private theorem widthEight_order :
    (rankedSlotOrders 2 8).1 ≤ 2^4927 := by
  let f := widthEightFallbackWitnesses
  let b := widthEightMarkerWitnesses
  have hf : ∀ p ∈ f, p.Prime ∧ 2048 < p ∧ p ≤ 3104 := by
    simp only [f,widthEightFallbackWitnesses,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    norm_num
  have hb : ∀ p ∈ b, p.Prime ∧ 3104 < p ∧ p ≤ 6208 := by
    simp only [b,widthEightMarkerWitnesses,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    norm_num
  have hA := widthEightFallbackCap_eq
  have hB := widthEightMarkerCap_eq
  have qf (i : ℕ) (hi : i < 32) : slotFallbackAt 8 i ≤ f.getD i 0 := by
    simp only [slotFallbackAt,show (8:ℕ) ≠ 1 by decide,ite_false]
    exact slotPrimeAt_le_of_sorted slotSearchCap_2048_32 (by decide +kernel) hf hi
  have qb (i j : ℕ) (hi : i < 32) (hj : j < 3) :
      rankedMarkerAt 2 8 i j ≤ b.getD (j+3*i) 0 := by
    simp only [rankedMarkerAt,show (8:ℕ) ≠ 1 by decide,and_false,false_and,ite_false,
      show ¬ 24 ≤ (8:ℕ) by decide,hA,Nat.reduceMul]
    exact slotPrimeAt_le_of_sorted slotSearchCap_3104_96 (by decide +kernel) hb (by change j+3*i < 96; omega)
  have ql (i : ℕ) (hi : i < 32) : rankedLowAt 2 8 i ≤ 19270688 := by
    simp only [rankedLowAt,show (8:ℕ) ≠ 1 by decide,and_false,false_and,ite_false,
      show ¬ 24 ≤ (8:ℕ) by decide,hA,hB,Nat.reduceMul]
    exact (slotPrimeAt_spec hi).2.2.trans_eq slotSearchCap_19269632_32
  have hl := listProdMap_le (l := List.range 32) (w := Function.const ℕ 19270688)
    (fun i hi => ql i (List.mem_range.mp hi))
  rw [List.map_const,List.prod_replicate,List.length_range] at hl
  have hf := listProdMap_le (l := List.range 32) (fun i hi => qf i (List.mem_range.mp hi))
  have hb := listProdMap_le (l := List.range 32) (fun i hi => Nat.mul_le_mul
    (Nat.mul_le_mul (qb i 0 (List.mem_range.mp hi) (by decide)) (qb i 1 (List.mem_range.mp hi) (by decide)))
    (qb i 2 (List.mem_range.mp hi) (by decide)))
  have hfall : rankedFallbackAt 2 8 = slotFallbackAt 8 := by
    funext i
    unfold rankedFallbackAt
    rw [ite_eq_right (by decide : ¬ ((2:ℕ)=2 ∧ (8:ℕ)=1))]
  have hf' := hf
  rw [← hfall] at hf'
  apply (rankedSlotOrder_le_products (k:=2) (m:=8) hl hb hf').trans
  dsimp only [f,b,widthEightFallbackWitnesses,widthEightMarkerWitnesses]
  decide +kernel

private theorem compileSlotWith_short_using_order (T : LeanWang.TileSet) {k m w N : ℕ}
    (hn : 0 < T.length) (hwm : w ≤ m) (hcap : T.length ≤ (slotRadix m w)^k)
    (hN : (rankedSlotOrders k m).1 ≤ N)
    (hH : 4*Rails.Strips.countCapAt 35 (fun _ => slotAssemblyRadius k m w)+4229 ≤ slotPeriodLowerBound k m) :
    let P := assemblyPrimeCap m (slotPrimeCap k m)
    let Y := slotStackTestCap P (slotDeckCap k m ((slotRadix m w)^k))
    scaledCubeCount (compileSlotWith T k m w) ≤
      mssPieceCap*N*(2*reservedPrimeThreshold Y P)*216*4222*
        (4*Rails.Strips.countCapAt 35 (fun _ => slotAssemblyRadius k m w)+1) := by
  let nr := rankedSlotOrders k m
  let P := assemblyPrimeCap m (slotPrimeCap k m)
  let X := slotStackTestCap P (numericalSlotTests T nr.1 k m w).length.succ
  let Y := slotStackTestCap P (slotDeckCap k m ((slotRadix m w)^k))
  have hR : slotPeriodLowerBound k m ≤ nr.2 := by
    obtain ⟨s,he,_,_,_⟩ := exists_ranked_parameters k m
    change slotPeriodLowerBound k m ≤ (rankedSlotOrders k m).2
    rw [rankedSlotOrders_eq s he]
    exact slotPeriodLowerBound_le s
  have hXY : X ≤ Y := max_le_max_left _ (max_le_max_left _ (numericalSlotTests_length T _ _ _ _))
  have hq : reservedPrimeCap X P ≤ 2*reservedPrimeThreshold Y P :=
    (reservedPrimeCap_le_twice_threshold X P).trans
      (Nat.mul_le_mul_left 2 (reservedPrimeThreshold_mono P (le_max_left ..) hXY))
  exact (compileSlotWith_volume T hn hwm hcap).2.2.2.trans
    ((reservedVolumeCap_mono hq).trans ((uniformSlotVolume _ _ _ _ _ _).trans
      (slotVolume_linear_le _ nr.2 (nr.1/35/nr.2) N _
        ((Nat.div_mul_le_self ..).trans ((Nat.div_le_self _ 35).trans hN)) (hH.trans hR))))

private theorem widthEightVolumeCheck (T : LeanWang.TileSet) (hn : 0 < T.length)
    (hcap : T.length ≤ (slotRadix 8 6)^2) :
    scaledCubeCount (compileSlotWith T 2 8 6) ≤ 2^5392 := by
  let nr := rankedSlotOrders 2 8
  have hN : nr.1 ≤ 2^4927 := widthEight_order
  have hA := widthEightFallbackCap_eq
  have hB := widthEightMarkerCap_eq
  have hC := widthEightLowCap_eq
  let H := slotAssemblyRadius 2 8 6
  let P := assemblyPrimeCap 8 (slotPrimeCap 2 8)
  let Y := slotStackTestCap P (slotDeckCap 2 8 ((slotRadix 8 6)^2))
  have hP : P = 19270688 := by
    simp only [P,assemblyPrimeCap,slotStackPrimeCap,slotPrimeCap,markerCap,SlotParameters.lowCap,
      show (8:ℕ) ≠ 0 by decide,show ¬24 ≤ (8:ℕ) by decide,ite_false,hA,hB,hC]
    decide
  have hH : H = max (fourValueRadius 0) ((19270688*6208^3*3104^2)^3) := by
    simp only [H,slotAssemblyRadius,slotOffsetFactorCap,markerCap,SlotParameters.lowCap,
      show (8:ℕ) ≠ 1 by decide,show ¬24 ≤ (8:ℕ) by decide,and_false,ite_false,hA,hB,hC,
      show min 8 (8+1-6) = 3 by decide]
  have hs : 4*Rails.Strips.countCapAt 35 (fun _ => H)+4229 ≤ slotPeriodLowerBound 2 8 ∧
      mssPieceCap*(2^4927)*(2*reservedPrimeThreshold Y P)*216*4222*
        (4*Rails.Strips.countCapAt 35 (fun _ => H)+1) ≤ 2^5392 := by
    change _ ∧ mssPieceCap*(2^4927)*(2*reservedPrimeThreshold
      (slotStackTestCap P (slotDeckCap 2 8 ((slotRadix 8 6)^2))) P)*216*4222*_ ≤ _
    rw [hP,hH,show slotRadix 8 6 = 20412 by decide]
    exact widthEightSmallArithmetic
  exact (compileSlotWith_short_using_order T hn (by decide) hcap hN hs.1).trans hs.2

private theorem widthFourTwo_order :
    (rankedSlotOrders 2 4).1 ≤
      2^1216*(10783264^32*widthFourMarkerPrimes.prod*widthFourFallbackPrimes.prod) := by
  have hf : ∀ p ∈ widthFourFallbackPrimes, p.Prime ∧ 2048 < p ∧ p ≤ 2592 := by
    simp only [widthFourFallbackPrimes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    norm_num
  have hb : ∀ p ∈ widthFourMarkerPrimes, p.Prime ∧ 2592 < p ∧ p ≤ 4160 := by
    simp only [widthFourMarkerPrimes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    norm_num
  have hA : fallbackCap 4 = 2592 := slotSearchCap_2048_16
  have hB : separateMarkerCap 2 4 = 4160 := by
    rw [separateMarkerCap,hA]
    exact slotSearchCap_2592_48
  have qf (i : ℕ) (hi : i < 16) :
      rankedFallbackAt 2 4 i ≤ widthFourFallbackPrimes.getD i 0 := by
    change slotFallbackAt 4 i ≤ _
    simp only [slotFallbackAt,show (4:ℕ) ≠ 1 by decide,ite_false]
    exact slotPrimeAt_le_of_sorted slotSearchCap_2048_16 (by decide +kernel) hf hi
  have qb (i j : ℕ) (hi : i < 16) (hj : j < 3) :
      rankedMarkerAt 2 4 i j ≤ widthFourMarkerPrimes.getD (j+3*i) 0 := by
    simp only [rankedMarkerAt,show (4:ℕ) ≠ 1 by decide,and_false,false_and,ite_false,
      show ¬ 24 ≤ (4:ℕ) by decide,hA,Nat.reduceMul]
    exact slotPrimeAt_le_of_sorted slotSearchCap_2592_48 (by decide +kernel) hb
      (by change j+3*i<48; omega)
  have ql (i : ℕ) (hi : i < 16) : rankedLowAt 2 4 i ≤ 10783264 := by
    simp only [rankedLowAt,show (4:ℕ) ≠ 1 by decide,and_false,false_and,ite_false,
      show ¬ 24 ≤ (4:ℕ) by decide,hA,hB,Nat.reduceMul]
    exact (slotPrimeAt_spec hi).2.2.trans_eq slotSearchCap_10782720_16
  have hl := listProdMap_le (l := List.range 16) (w := Function.const ℕ 10783264)
    (fun i hi => ql i (List.mem_range.mp hi))
  rw [List.map_const,List.prod_replicate,List.length_range] at hl
  have hf' := listProdMap_le (l := List.range 16) (fun i hi => qf i (List.mem_range.mp hi))
  have hb' := listProdMap_le (l := List.range 16) (fun i hi => Nat.mul_le_mul
    (Nat.mul_le_mul (qb i 0 (List.mem_range.mp hi) (by decide)) (qb i 1 (List.mem_range.mp hi) (by decide)))
    (qb i 2 (List.mem_range.mp hi) (by decide)))
  apply (rankedSlotOrder_le_products (k:=2) (m:=4) hl hb' hf').trans
  have he : ((10783264:ℕ)^16)^2 = 10783264^32 := by rw [←pow_mul]
  rw [he]
  have hfb : ((List.range 16).map fun i => widthFourFallbackPrimes.getD i 0).prod =
      widthFourFallbackPrimes.prod := by decide +kernel
  have hmk : ((List.range 16).map fun i => widthFourMarkerPrimes.getD (0+3*i) 0 *
      widthFourMarkerPrimes.getD (1+3*i) 0 * widthFourMarkerPrimes.getD (2+3*i) 0).prod =
      widthFourMarkerPrimes.prod := by decide +kernel
  rw [hfb,hmk]

private theorem widthFourTwo_arithmetic :
    let N := 2^1216*(10783264^32*widthFourMarkerPrimes.prod*widthFourFallbackPrimes.prod)
    let X := slotStackTestCap 10783264 (slotDeckCap 2 4 (108^2))
    let H := max (2^68) ((10783264*4160^3*2592^2)^2)
    let S := 4*Rails.Strips.countCapAt 35 (fun _ => H)
    S+4229 ≤ slotPeriodLowerBound 2 4 ∧
      mssPieceCap*N*(2*reservedPrimeThreshold X 10783264)*216*4222*(S+1) ≤ 2^3000 := by
  simp only [slotDeckCap,arithmeticBaseline_length_exact]
  decide +kernel

theorem compileSlotWith_widthFourTwo_bound (T : LeanWang.TileSet) (hn : 0<T.length)
    (hcap : T.length ≤ (slotRadix 4 3)^2) : scaledCubeCount (compileSlotWith T 2 4 3) ≤ 2^3000 := by
  have hA : fallbackCap 4 = 2592 := slotSearchCap_2048_16
  have hB : separateMarkerCap 2 4 = 4160 := by
    rw [separateMarkerCap,hA]
    exact slotSearchCap_2592_48
  have hC : separateLowCap 2 4 = 10783264 := by
    rw [separateLowCap,hA,hB]
    exact slotSearchCap_10782720_16
  have hP : assemblyPrimeCap 4 (slotPrimeCap 2 4) = 10783264 := by
    simp only [assemblyPrimeCap,slotPrimeCap,slotStackPrimeCap,markerCap,SlotParameters.lowCap,
      show ¬24≤(4:ℕ) by decide,show (4:ℕ)≠0 by decide,ite_false,hA,hB,hC]
    decide
  have hH : slotAssemblyRadius 2 4 3 = max (2^68) ((10783264*4160^3*2592^2)^2) := by
    simp only [slotAssemblyRadius,slotOffsetFactorCap,markerCap,SlotParameters.lowCap,
      show (4:ℕ)≠1 by decide,show ¬24≤(4:ℕ) by decide,and_false,ite_false,hA,hB,hC,
      show fourValueRadius 0 = 2^68 by decide,show min 4 (4+1-3) = 2 by decide]
  have h := compileSlotWith_short_using_order T hn (by decide : 3≤4) hcap widthFourTwo_order
    (by rw [hH]; exact widthFourTwo_arithmetic.1)
  dsimp only at h
  rw [hP,hH,show slotRadix 4 3 = 108 by decide] at h
  exact h.trans widthFourTwo_arithmetic.2

private def widthEightEstimateValue (k A B C : ℕ) :=
  let P := max 4 (max slotBasePrimeCap (max A (max B C)))
  let X := stackTestCap P (slotDeckCap k 8 (20412^k))
  let H := max (fourValueRadius 0) ((C*B^3*A^2)^3)
  let N := order ArithmeticMarkers.Grouped.layout*((C^2*B^3)^(16*k)*A^32)
  10^35*N*X^3*(H+1)^2

private theorem slotRefinedEstimate_widthEight_eq {k B C : ℕ}
    (hB : separateMarkerCap k 8 = B) (hC : separateLowCap k 8 = C) :
    slotRefinedEstimate k 8 6 = widthEightEstimateValue k 3104 B C := by
  have hA : fallbackCap 8 = 3104 := slotSearchCap_2048_32
  have hcount : 2*k*8 = 16*k := by omega
  simp only [slotRefinedEstimate,widthEightEstimateValue,slotStackPrimeCap,slotPrimeCap,
    slotAssemblyRadius,slotOffsetFactorCap,markerCap,SlotParameters.lowCap,
    show (8:ℕ) ≠ 1 by decide,show ¬ 24 ≤ (8:ℕ) by decide,and_false,ite_false,
    hA,hB,hC,hcount,show slotRadix 8 6 = 20412 by decide,show min 8 (8+1-6) = 3 by decide,
    show 4*8 = 32 by decide]

private theorem widthEightEstimateValues :
    widthEightEstimateValue 3 3104 7744 24038944 ≤ 2^7500 ∧
    widthEightEstimateValue 4 3104 9280 28807200 ≤ 2^9500 ∧
    widthEightEstimateValue 5 3104 10816 33575456 ≤ 2^11500 := by
  simp only [widthEightEstimateValue,slotDeckCap,arithmeticBaseline_length_exact]
  decide +kernel

theorem slotRefinedEstimate_widthEight {k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 5) :
    slotRefinedEstimate k 8 6 ≤ 2^widthEightExponent k := by
  have hA : fallbackCap 8 = 3104 := slotSearchCap_2048_32
  interval_cases k
  · have hB : separateMarkerCap 3 8 = 7744 := by
      rw [separateMarkerCap,hA]
      exact slotSearchCap_3104_144
    have hC : separateLowCap 3 8 = 24038944 := by
      rw [separateLowCap,hA,hB]
      exact slotSearchCap_24037376_48
    rw [slotRefinedEstimate_widthEight_eq hB hC]
    exact widthEightEstimateValues.1
  · have hB : separateMarkerCap 4 8 = 9280 := by
      rw [separateMarkerCap,hA]
      exact slotSearchCap_3104_192
    have hC : separateLowCap 4 8 = 28807200 := by
      rw [separateLowCap,hA,hB]
      exact slotSearchCap_28805120_64
    rw [slotRefinedEstimate_widthEight_eq hB hC]
    exact widthEightEstimateValues.2.1
  · have hB : separateMarkerCap 5 8 = 10816 := by
      rw [separateMarkerCap,hA]
      exact slotSearchCap_3104_240
    have hC : separateLowCap 5 8 = 33575456 := by
      rw [separateLowCap,hA,hB]
      exact slotSearchCap_33572864_80
    rw [slotRefinedEstimate_widthEight_eq hB hC]
    exact widthEightEstimateValues.2.2

theorem compileSlotWith_widthEight_bound (T : LeanWang.TileSet) (hn : 0 < T.length)
    (hcap : T.length ≤ 20412^2) : scaledCubeCount (compileSlotWith T 2 8 6) ≤ 2^widthEightExponent 2 :=
  widthEightVolumeCheck T hn (by simpa only [show slotRadix 8 6 = 20412 by decide] using hcap)

theorem compileSlot_correct (T : LeanWang.TileSet) (hn : 0 < T.length) :
    let U := compileSlot T
    U ≠ [] ∧ FaceConnected U ∧ (LeanWang.TilesPlane T ↔ TranslationTiling.Tiles U) := by
  dsimp only
  by_cases h : T.length ≤ 1
  · have he : T.length = 1 := by omega
    obtain ⟨hne,hconn,hiff,_⟩ := compileSlotWith_emptyWord T he
    simpa only [compileSlot,slotDimensions,ite_eq_left h] using And.intro hne (And.intro hconn hiff)
  by_cases hs : T.length ≤ 27
  · let k := if T.length ≤ 3 then 1 else if T.length ≤ 9 then 2 else 3
    have hc : T.length ≤ (slotRadix 1 1)^k := by
      dsimp [k]
      split
      · assumption
      · split <;> assumption
    obtain ⟨hne,hconn,hiff,_⟩ := compileSlotWith_correct T (k := k) (m := 1) (w := 1)
      hn (by decide) (by decide) hc
    simpa only [compileSlot,slotDimensions,ite_eq_right h,ite_eq_left hs,k] using
      And.intro hne (And.intro hconn hiff)
  let t := wideSlotLength T.length
  have ht : 0 < t := (by decide : 0 < 1).trans_le (le_max_left ..)
  obtain ⟨hne,hconn,hiff,_⟩ := compileSlotWith_correct T
    (k := slotPackedDigits T.length t) (m := 4*t) (w := 3*t)
    hn (by omega) (by omega) (slotPackedDigits_capacity _ _ ht)
  simpa only [compileSlot,slotDimensions,ite_eq_right h,ite_eq_right hs,t] using
    And.intro hne (And.intro hconn hiff)

theorem compileSlot_large (T : LeanWang.TileSet) (h : 28 ≤ T.length) :
    let t := wideSlotLength T.length
    scaledCubeCount (compileSlot T) ≤ slotRefinedEstimate (slotPackedDigits T.length t) (4*t) (3*t) := by
  let t := wideSlotLength T.length
  have ht : 0 < t := (by decide : 0 < 1).trans_le (le_max_left ..)
  simpa only [compileSlot,slotDimensions,ite_eq_right (by omega : ¬ T.length ≤ 1),
      ite_eq_right (by omega : ¬ T.length ≤ 27),t] using
    (compileSlotWith_correct T (k := slotPackedDigits T.length t) (m := 4*t) (w := 3*t)
      (by omega) (by omega) (by omega) (slotPackedDigits_capacity _ _ ht)).2.2.2

theorem compileSlot_large_sharp (T : LeanWang.TileSet) (h : 28 ≤ T.length) :
    let t := wideSlotLength T.length
    scaledCubeCount (compileSlot T) ≤ slotSharpEstimate (slotPackedDigits T.length t) (4*t) (3*t) := by
  let t := wideSlotLength T.length
  have ht : 0 < t := (by decide : 0 < 1).trans_le (le_max_left ..)
  simpa only [compileSlot,slotDimensions,ite_eq_right (by omega : ¬ T.length ≤ 1),
      ite_eq_right (by omega : ¬ T.length ≤ 27),t] using
    (compileSlotWith_sharp T (k := slotPackedDigits T.length t) (m := 4*t) (w := 3*t)
      (by omega) (by omega) (by omega) (slotPackedDigits_capacity _ _ ht)).2.2.2

/-- The one-tile size estimate for the same compiler. -/
theorem compileSlot_one (T : LeanWang.TileSet) (hn : T.length = 1) :
    (compileSlot T).length ≤ 2^1075 := by
  simpa [compileSlot,slotDimensions,hn] using (compileSlotWith_emptyWord T hn).2.2.2

theorem compileSlot_widthOneThree (T : LeanWang.TileSet) (hlo : 10 ≤ T.length) (hhi : T.length ≤ 27)
    (hH : 4*Rails.Strips.countCapAt 35 (fun _ => slotAssemblyRadius 3 1 1)+4229 ≤ slotPeriodLowerBound 3 1) :
    scaledCubeCount (compileSlot T) ≤ slotShortEstimate 3 1 1 := by
  have hc : T.length ≤ (slotRadix 1 1)^3 := hhi
  simpa only [compileSlot,slotDimensions,ite_eq_right (by omega : ¬ T.length ≤ 1),
    ite_eq_right (by omega : ¬ T.length ≤ 3),ite_eq_right (by omega : ¬ T.length ≤ 9),
    ite_eq_left hhi] using compileSlotWith_short T (by omega) (by decide) hc hH

theorem compileSlot_widthFour (T : LeanWang.TileSet) (hn : 28 ≤ T.length)
    (ht : wideSlotLength T.length = 1)
    (hH : 4*Rails.Strips.countCapAt 35
        (fun _ => slotAssemblyRadius (slotPackedDigits T.length 1) 4 3)+4229 ≤ slotPeriodLowerBound (slotPackedDigits T.length 1) 4) :
    scaledCubeCount (compileSlot T) ≤ slotShortEstimate (slotPackedDigits T.length 1) 4 3 := by
  have hn₁ : ¬ T.length ≤ 1 := by omega
  have hn₂₇ : ¬ T.length ≤ 27 := by omega
  have hcap := slotPackedDigits_capacity T.length 1 (by decide)
  simpa only [compileSlot,slotDimensions,ite_eq_right hn₁,ite_eq_right hn₂₇,ht] using
    compileSlotWith_short T (k := slotPackedDigits T.length 1) (m := 4) (w := 3)
      (by omega) (by decide) hcap hH

end
end TranslationTiling.Compiler.Size
