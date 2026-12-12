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

end TranslationTiling.FiniteCompiler.Packed.CommonEight
