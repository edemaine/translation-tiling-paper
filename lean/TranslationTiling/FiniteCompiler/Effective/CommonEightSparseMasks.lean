import TranslationTiling.FiniteCompiler.Effective.CommonEightSparseSupport
import TranslationTiling.FiniteCompiler.Effective.CommonSlotNumericalDeck

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight

open Compiler Compiler.Effective FiniteCompiler.Effective SharedCoordinates
open _root_.TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters

set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

private theorem low_dvd_fixedOrder (i : ArithmeticMarkers.CommonEight.Row) :
    ArithmeticMarkers.CommonEight.layout.lowSize i∣order ArithmeticMarkers.CommonEight.layout := by
  rw [ArithmeticMarkers.CommonEight.order_eq]
  exact (by decide +kernel : ∀ j : ArithmeticMarkers.CommonEight.Row,
    ArithmeticMarkers.CommonEight.lowSize j ∣ ArithmeticMarkers.CommonEight.fullOrder) i

private theorem sparse_arithmetic {N : ℕ} {A : CyclicTile}
    (hA : A∈numericalArithmeticMasks N 0 0) {f : CyclicPoint} (hf : f∈A) :
    ArithmeticMarkers.CommonEight.sparseSupport f.2 := by
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hA
  obtain ⟨g,hg,hgf⟩ := List.mem_flatMap.mp hf
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hgf
  have he := (of_decide_eq_true (List.mem_filter.mp hn).2 :
    n%order ArithmeticMarkers.CommonEight.layout = g.2%order ArithmeticMarkers.CommonEight.layout ∧
      KernelTest (extraLows 0 0) n).1
  obtain ⟨i,hi⟩ := ArithmeticMarkers.CommonEight.sparse_baseline hB hg
  refine ⟨i,fun j hj => Nat.dvd_of_mod_eq_zero ?_⟩
  have h := (Nat.ModEq.of_dvd (low_dvd_fixedOrder j) (show n ≡ g.2 [MOD _] from he))
  exact Nat.ModEq.trans h (Nat.modEq_zero_iff_dvd.mpr (hi j hj))

private theorem cycle_plane_zero {N : ℕ} {xs : GuardedAssignments} {A : CyclicTile}
    (hA : A∈numericalSlotCycle N 0 0 xs) {f : CyclicPoint} (hf : f∈A) : f.1=0 := by
  unfold numericalSlotCycle at hA
  split at hA
  · exact (List.not_mem_nil hA).elim
  · have hc := List.mem_singleton.mp hA
    rw [hc] at hf
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp hf
    rfl

/-- With an empty Wang word, horizontal mask points have at most one nonzero
low digit. The vertical cycles have no horizontal points. -/
theorem emptyWord_mask_sparse (T : LeanWang.TileSet) {N R : ℕ} {A : CyclicTile}
    (hA : A∈numericalKernel N R :: numericalSlotTests T N 0 0 0)
    {f : CyclicPoint} (hf : f∈A) (hn : f.1≠0) : ArithmeticMarkers.CommonEight.sparseSupport f.2 := by
  have horiz :
      numericalAnchorMasks N 0 0 = [] ∧ numericalMarkerMasks N 0 0 = [] ∧
      numericalFallbackMasks N 0 0 = [] ∧ numericalSlotActivationMasks N 0 0 0 = [] := by
    simp [numericalAnchorMasks,numericalMarkerMasks,numericalFallbackMasks,numericalSlotActivationMasks]
  rcases List.mem_cons.mp hA with ha|ha
  · rw [ha] at hf
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp hf
    exact (hn rfl).elim
  · simp only [numericalSlotTests,horiz.1,horiz.2.1,horiz.2.2.1,horiz.2.2.2,
      List.append_nil,List.mem_append] at ha
    rcases ha with (ha|ha)|ha
    · exact sparse_arithmetic ha hf
    · obtain ⟨xs,_,hx⟩ := List.mem_flatMap.mp ha
      exact (hn (cycle_plane_zero hx hf)).elim
    · obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp ha
      exact (hn (cycle_plane_zero hp hf)).elim

end TranslationTiling.FiniteCompiler.Packed.CommonEight
