import TranslationTiling.FiniteCompiler.Effective.CommonEightCompiler
import TranslationTiling.FiniteCompiler.Effective.CommonTernaryRectangle

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight

open Compiler.Size Compiler.Effective Compiler.StripLift FiniteCompiler.Effective
open _root_.TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters

noncomputable section
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
attribute [local irreducible] slotSearchCap slotPrimeAt compileSlotWith
  slotWindowCap reservedCap rankedSlotOrders

def coarseMarkerCap (k : ℕ) : ℕ := slotWindowCap 2208 (6*k)
def coarseLowCap (k : ℕ) : ℕ := slotWindowCap (2208*coarseMarkerCap k) (2*k)
def coarseRadius (k : ℕ) : ℕ := max (2^68) (coarseLowCap k*coarseMarkerCap k^3*2208^2)
def coarseCount (k : ℕ) : ℕ := 1172*coarseRadius k+631
def coarseStack (k : ℕ) : ℕ :=
  reservedCap (slotStackTestCap (coarseLowCap k) (slotDeckCap k 1 (3^k))) (coarseLowCap k)

private theorem slotWindowCap_mono_left {a b c : ℕ} (h : a≤b) :
    slotWindowCap a c≤slotWindowCap b c := by
  unfold slotWindowCap
  exact Nat.mul_le_mul_left 8 (max_le_max_right _ h)

private theorem coarseMarker_ge (k : ℕ) : 2208≤coarseMarkerCap k := by
  unfold coarseMarkerCap slotWindowCap
  exact (le_max_left ..).trans (Nat.le_mul_of_pos_left _ (by decide))

private theorem coarseLow_ge (k : ℕ) : coarseMarkerCap k≤coarseLowCap k := by
  have h : coarseMarkerCap k≤2208*coarseMarkerCap k := Nat.le_mul_of_pos_left _ (by decide)
  unfold coarseLowCap slotWindowCap
  exact (h.trans (le_max_left ..)).trans (Nat.le_mul_of_pos_left _ (by decide))

private theorem fallbackOne_eq : fallbackCap 1=2208 := slotSearchCap_2048_4


private theorem markerOne_le (k : ℕ) : markerCap k 1≤coarseMarkerCap k := by
  simp only [markerCap,show ¬24≤(1:ℕ) by decide,ite_eq_right,separateMarkerCap,
    fallbackOne_eq,Nat.mul_one,coarseMarkerCap]
  exact slotSearchCap_le_window (by decide)


private theorem lowOne_le (k : ℕ) : lowCap k 1≤coarseLowCap k := by
  have hsmall : ¬24≤(1:ℕ) := by decide
  have hB : 2208≤separateMarkerCap k 1 := by
    unfold separateMarkerCap
    rw [fallbackOne_eq]
    exact threshold_le_slotSearchCap ..
  have hB' : separateMarkerCap k 1≤coarseMarkerCap k := by
    have h := markerOne_le k
    rwa [markerCap,if_neg hsmall] at h
  rw [SlotParameters.lowCap,if_neg hsmall,separateLowCap,fallbackOne_eq,Nat.mul_one,
    coarseLowCap]
  refine (slotSearchCap_le_window ?_).trans (slotWindowCap_mono_left (Nat.mul_le_mul_left 2208 hB'))
  exact (show 512≤2208 by decide).trans
    (hB.trans (Nat.le_mul_of_pos_left _ (by decide)))


private theorem assemblyPrime_le (k : ℕ) :
    assemblyPrimeCap 1 (slotPrimeCap k 1)≤coarseLowCap k := by
  have h := (coarseMarker_ge k).trans (coarseLow_ge k)
  unfold assemblyPrimeCap slotStackPrimeCap slotPrimeCap
  rw [if_neg (show (1:ℕ)≠0 by decide),fallbackOne_eq]
  exact max_le ((by decide : 4≤2208).trans h) (max_le ((by decide : 2048≤2208).trans h)
    (max_le h (max_le ((markerOne_le k).trans (coarseLow_ge k)) (lowOne_le k))))


private theorem radius_le (k : ℕ) {j : ℕ} (hj : j<17) :
    (slotAssemblyRadii k 1 1).getD j 0≤coarseRadius k := by
  apply (slotAssemblyRadii_le hj).trans
  unfold slotAssemblyRadius coarseRadius
  have h : fourValueRadius 0 = 2^68 := by simp [fourValueRadius]
  rw [h,show min 1 (1+1-1)=1 by decide,pow_one]
  exact max_le_max_left _ ((slotOffsetFactorCap_le k 1).trans
    (Nat.mul_le_mul (Nat.mul_le_mul (lowOne_le k)
      (Nat.pow_le_pow_left (markerOne_le k) 3)) (le_of_eq (congrArg (·^2) fallbackOne_eq))))


private theorem stackCap_mono {P P' X X' : ℕ} (hp : P≤P') (hn : X≤X') :
    reservedCap (slotStackTestCap P X) P≤reservedCap (slotStackTestCap P' X') P' := by
  have hm : slotStackTestCap P X≤slotStackTestCap P' X' := by
    unfold slotStackTestCap
    exact max_le_max_left _ (max_le_max (Nat.add_le_add_right (Nat.sqrt_le_sqrt hp) 1) hn)
  have hl : Stacking.differenceLog (slotStackTestCap P X)≤
      Stacking.differenceLog (slotStackTestCap P' X') := by
    unfold Stacking.differenceLog
    exact Nat.add_le_add_right (Nat.log_mono_right (Nat.mul_le_mul_left _ hm)) _
  unfold reservedCap reservedThreshold
  gcongr


private theorem slotWindowCap_mono {t t' n n' : ℕ} (ht : t≤t') (hn : n≤n') :
    slotWindowCap t n≤slotWindowCap t' n' := by
  have h : Nat.log 2 (n+16)≤Nat.log 2 (n'+16) := Nat.log_mono_right (by omega)
  unfold slotWindowCap guardedPrimeCap
  gcongr

private theorem coarseRadius_mono {k l : ℕ} (hkl : k≤l) :
    coarseRadius k≤coarseRadius l := by
  have hm : coarseMarkerCap k≤coarseMarkerCap l :=
    slotWindowCap_mono le_rfl (Nat.mul_le_mul_left 6 hkl)
  have hl : coarseLowCap k≤coarseLowCap l :=
    slotWindowCap_mono (Nat.mul_le_mul_left 2208 hm) (Nat.mul_le_mul_left 2 hkl)
  unfold coarseRadius
  exact max_le_max_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hl (Nat.pow_le_pow_left hm _)))

private theorem numericalLowSum_le (k : ℕ) :
    (numericalSlotLows k 1).sum ≤ (14+2*k+4)*coarseLowCap k := by
  obtain ⟨s,hs,_,_,hR⟩ := exists_ranked_parameters k 1
  have hc := (coarseMarker_ge k).trans (coarseLow_ge k)
  have hlow (r : ℕ) (hr : r ∈ numericalSlotLows k 1) : r≤coarseLowCap k := by
    obtain ⟨i,rfl⟩ := (numericalSlotLows_mem s hs r).mp hr
    rcases i with i|i|i
    · exact (show ArithmeticMarkers.CommonEight.lowSize i≤2208 from
        (by decide +kernel : ∀ j : ArithmeticMarkers.CommonEight.Row,
          ArithmeticMarkers.CommonEight.lowSize j≤2208) i).trans hc
    · exact (hR i).trans (lowOne_le k)
    · exact (by decide : 1≤2208).trans hc
  classical
  unfold numericalSlotLows
  simpa using (listSumMap_le (as:=List.range (14+2*k*1+4*1))
    (f:=fun i => (numericalSlotRow k 1 i).1) (g:=fun _ => coarseLowCap k)
    (fun i hi => hlow _ (List.mem_map.mpr ⟨i,hi,rfl⟩)))

private theorem coarseFrame_le {k : ℕ} (hk : 7≤k) (hK : k≤647) :
    sparseFrameOverhead (Rails.RectangularStrips.tightCountCap
      (fun j => (slotAssemblyRadii k 1 1).getD j 0)) (55*(numericalSlotLows k 1).sum+7) ≤ 2^(108+22*k) := by
  have ha := (tightCount_mono _ _ (fun j hj => radius_le k hj)).trans_eq (tightCount_const _)
  by_cases h7 : k=7
  · subst k
    apply (sparseFrameOverhead_mono (show _ ≤ coarseCount 7 from ha)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 55 (numericalLowSum_le 7)) 7)).trans
    decide +kernel
  have hc : coarseCount k≤coarseCount 647 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 1172 (coarseRadius_mono hK)) 631
  have hm : coarseMarkerCap k≤coarseMarkerCap 647 :=
    slotWindowCap_mono le_rfl (Nat.mul_le_mul_left 6 hK)
  have hl : coarseLowCap k≤coarseLowCap 647 :=
    slotWindowCap_mono (Nat.mul_le_mul_left 2208 hm) (Nat.mul_le_mul_left 2 hK)
  have hS : (numericalSlotLows k 1).sum ≤ (14+2*647+4)*coarseLowCap 647 :=
    (numericalLowSum_le k).trans (Nat.mul_le_mul (by omega) hl)
  calc
    _ ≤ sparseFrameOverhead (coarseCount 647) (55*((14+2*647+4)*coarseLowCap 647)+7) :=
      sparseFrameOverhead_mono ((show _≤coarseCount k from ha).trans hc)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 55 hS) 7)
    _ ≤ 2^(108+22*8) := by decide +kernel
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- In the intermediate ternary range, the sparse frame volume is linear
in the cyclic order. -/
theorem ternaryVolume_of_bounds (T : LeanWang.TileSet) {k N : ℕ}
    (hk : 7≤k) (hK : k≤647) (hT : 0<T.length) (hcap : T.length≤3^k)
    (hOrd : (rankedSlotOrders k 1).1/35≤N)
    (hR : 2^(108+22*k)≤(rankedSlotOrders k 1).2) :
    scaledCubeCount (compileSlotWith T k 1 1)≤294120*N*coarseStack k := by
  let nr := rankedSlotOrders k 1
  let P := assemblyPrimeCap 1 (slotPrimeCap k 1)
  let X := (numericalSlotTests T nr.1 k 1 1).length.succ
  have hv := compileSlotWith_sparseVolume T hT hcap ((coarseFrame_le hk hK).trans hR)
  have hX : X≤slotDeckCap k 1 (3^k) := numericalSlotTests_length T nr.1 k 1 1
  have hstack : reservedPrimeCapWith true (slotStackTestCap P X) P≤coarseStack k :=
    ((reservedPrimeCap_four_le ..).trans (reservedPrimeCap_le_reservedCap ..)).trans
      (stackCap_mono (assemblyPrime_le k) hX)
  exact hv.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hOrd) hstack)

end
end TranslationTiling.FiniteCompiler.Packed.CommonEight
