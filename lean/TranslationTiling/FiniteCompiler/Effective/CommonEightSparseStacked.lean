import TranslationTiling.FiniteCompiler.Effective.CommonEightSparseMasks
import TranslationTiling.FiniteCompiler.Effective.SeedQuotientAssembly
import TranslationTiling.FiniteCompiler.Effective.SparseColumn

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight

open Compiler Compiler.Effective Compiler.StripLift FiniteCompiler.Effective SharedCoordinates
open ArithmeticMarkers.CommonEight (Row fullOrder layout lowSize sparseSupport)
open _root_.TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters
open scoped BigOperators

local notation "basePeriod" => ArithmeticMarkers.CommonEight.period

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

private theorem period_dvd_quotient :
    basePeriod ∣ seedQuotientOrder fullOrder := by
  rw [← ArithmeticMarkers.CommonEight.order_eq,← ArithmeticMarkers.CommonEight.period_eq]
  exact period_dvd_seedQuotient layout

theorem maskedLowPreserved {n m : ℕ}
    (hne : n ≡ m [MOD seedQuotientOrder fullOrder]) (h : sparseSupport m) : sparseSupport n := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i,fun j hj => ?_⟩
  have hd : layout.lowSize j∣basePeriod := by
    rw [← ArithmeticMarkers.CommonEight.period_eq]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  exact Nat.modEq_zero_iff_dvd.mp
    ((hne.of_dvd (hd.trans period_dvd_quotient)).trans (Nat.modEq_zero_iff_dvd.mpr (hi j hj)))

private noncomputable def emptyWordMasks (T : LeanWang.TileSet) : List CyclicTile :=
  numericalKernel fullOrder basePeriod :: numericalSlotTests T fullOrder 0 0 0

theorem emptyWord_shear_sparse (T : LeanWang.TileSet) {P : ℕ}
    {c : PartitionCertificate} (hc : PartitionValid ((emptyWordMasks T).length-1) P c)
    (hcop : Nat.Coprime (seedQuotientOrder fullOrder) c.1) {f : CyclicPoint}
    (hf : f ∈ (shearData (seedQuotientOrder fullOrder*c.1,stackCodes
      (seedQuotientOrder fullOrder,c,emptyWordMasks T))).2) (h₁ : f.1≠0) : sparseSupport f.2 := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  have hpos : 0 < seedQuotientOrder fullOrder := by decide +kernel
  obtain ⟨A,hA,w,hw,he,hm⟩ := stack_mem_preserves_residue (emptyWordMasks T) c hc hcop hpos hg
  have hne : w.1≠0 := by
    intro he₀
    apply h₁
    simp [shearPlane,he,he₀]
  exact maskedLowPreserved hm (emptyWord_mask_sparse T (N:=fullOrder) (R:=basePeriod) hA hw hne)

theorem emptyWord_shear_period (q : ℕ) : basePeriod ∣ seedQuotientOrder fullOrder*q :=
  period_dvd_quotient.trans (dvd_mul_right ..)

private theorem slotLow_pairwise {k m : ℕ} (s : SlotParameters k m) :
    Pairwise fun i j => (s.layout.lowSize i).Coprime (s.layout.lowSize j) := by
  intro i j hij
  rcases i with i|i
  · rcases j with j|j
    · have h : i ≠ j := fun e => hij (congrArg Sum.inl e)
      exact (by decide +kernel : ∀ i j : Row, i ≠ j → (lowSize i).Coprime (lowSize j)) i j h
    · rcases j with j|j
      · change (layout.lowSize i).Coprime (s.low j)
        exact (s.coprime_arithmetic (.inl (j,none))).symm.coprime_dvd_left
          (by
            rw [ArithmeticMarkers.CommonEight.order_eq]
            exact (by decide +kernel : ∀ a : Row, layout.lowSize a ∣ fullOrder) i)
      · exact Nat.coprime_one_right _
  · rcases i with i|i
    · rcases j with j|j
      · change (s.low i).Coprime (layout.lowSize j)
        exact (s.coprime_arithmetic (.inl (i,none))).coprime_dvd_right
          (by
            rw [ArithmeticMarkers.CommonEight.order_eq]
            exact (by decide +kernel : ∀ a : Row, layout.lowSize a ∣ fullOrder) j)
      · rcases j with j|j
        · exact (Nat.coprime_primes (s.prime_isPrime (.inl (i,none))) (s.prime_isPrime (.inl (j,none)))).mpr
            (fun h => hij (congrArg (fun a => Sum.inr (Sum.inl a))
              (congrArg Prod.fst (Sum.inl.inj (s.prime_injective h)))))
        · exact Nat.coprime_one_right _
    · exact Nat.coprime_one_left _

private theorem slotLow_sum {k m : ℕ} (s : SlotParameters k m)
    (hs : s.prime = rankedSlotPrime k m) : (∑ i, s.layout.lowSize i) = (numericalSlotLows k m).sum := by
  calc
    _ = ∑ i : SlotRow k m, (numericalSlotRow k m (slotRowEquiv k m i).val).1 :=
      Finset.sum_congr rfl (fun i _ => by rw [slotRowEquiv_val]; exact (congrArg Prod.fst (numericalSlotRow_eq s hs i)).symm)
    _ = ∑ j : Fin (16+2*k*m+4*m), (numericalSlotRow k m j.val).1 :=
      (slotRowEquiv k m).sum_comp (fun j : Fin (16+2*k*m+4*m) => (numericalSlotRow k m j.val).1)
    _ = _ := by
      have hr (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
        apply List.ext_getElem <;> simp
      rw [← List.sum_ofFn,List.ofFn_eq_map,numericalSlotLows,← hr,List.map_map]
      rfl

/-- For a width-one layout, every planar port changes at most one low residue. -/
theorem widthOne_jumps_le {k P X : ℕ} {H : List ℕ} (s : SlotParameters k 1)
    (hs : s.prime = rankedSlotPrime k 1) (T : LeanWang.TileSet)
    (hX : 2313 ≤ X) (hroot : P.sqrt+1≤X)
    (hcount : (numericalSlotTests T (order s.layout) k 1 1).length.succ≤X)
    (hprime : PrimeBound (order s.layout) P) :
    let L := numericalKernel (order s.layout) s.period :: numericalSlotTests T (order s.layout) k 1 1
    let z : GuardedAssemblyBySlopeData := (((order s.layout,P,X),s.period,H),L)
    (sparseJumps (quotientArgs z)).toFinset.card ≤ 55*(numericalSlotLows k 1).sum+7 := by
  let N := order s.layout
  let R := s.period
  let L := numericalKernel N R :: numericalSlotTests T N k 1 1
  let z : GuardedAssemblyBySlopeData := (((N,P,X),R,H),L)
  let M := seedQuotientOrder N
  let d := sparseReserveData (quotientArgs z)
  let c := reservedPartitionWith true d
  have hMd : M∣N := seedQuotientOrder_dvd s.layout
  have hM : 0<M := Nat.pos_of_dvd_of_pos hMd s.positive_order
  have hP : PrimeBound M P := by
    intro p hp
    have hle := Nat.le_of_dvd s.positive_order hMd
    rcases hprime p (List.mem_range.mpr ((List.mem_range.mp hp).trans_le (Nat.succ_le_succ hle))) with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl fun h' => h (h'.trans hMd))
    · exact Or.inr (Or.inr h)
  have hP₁ : P≤X^2 := (Nat.lt_succ_sqrt' P).le.trans (Nat.pow_le_pow_left hroot _)
  have hP₂ : P+3≤2*X^2 := by nlinarith
  have hl : 5≤Stacking.differenceLog X := by
    unfold Stacking.differenceLog
    have ht := (Nat.le_log_iff_pow_le (by decide : 1<2) (by omega : 2*X≠0)).mpr
      (show 2^4≤2*X by omega)
    omega
  have hL : L.length-1+1 = (numericalSlotTests T N k 1 1).length.succ := by simp [L]
  have hready : ReserveReady d := ⟨⟨hM,hL.trans_le hcount,hP₁,hP⟩,by change 0<L.length-1+1; rw [hL]; omega,hl,hP₂⟩
  obtain ⟨hc,hcop,_,_⟩ := reservedPartitionWith_prime_spec true d hready
  let r := s.layout.lowSize
  have hm : ∀ f∈(sparseStack (quotientArgs z)).2, f.1≠0 → Rails.SparseResidues.OnlyOne r f.2 := by
    intro f hf hne
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    obtain ⟨A,hA,w,hw,he,hm⟩ := stack_mem_preserves_residue L c hc hcop hM hg
    have hw' : w.1≠0 := by
      intro hzero
      apply hne
      simp [shearPlane,he,hzero]
    obtain ⟨i,hi⟩ := widthOne_mask_sparse s hs T hA hw hw'
    refine ⟨i,fun j hj => Int.natCast_dvd_natCast.mpr (Nat.modEq_zero_iff_dvd.mp ?_)⟩
    have hd : r j ∣ R := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    exact (hm.of_dvd (hd.trans (period_dvd_seedQuotient s.layout))).trans
      (Nat.modEq_zero_iff_dvd.mpr (hi j hj))
  have hsub := RectangularLattice.observedJumps_subset r s.layout.lowSize_pos (slotLow_pairwise s)
    (sparseStack (quotientArgs z)).2 hm
  have hc := (Finset.card_le_card hsub).trans (Rails.SparseResidues.exceptional_card r s.layout.lowSize_pos)
  change _ ≤ 55*(∑ i, s.layout.lowSize i)+7 at hc
  rwa [slotLow_sum s hs] at hc

end TranslationTiling.FiniteCompiler.Packed.CommonEight
