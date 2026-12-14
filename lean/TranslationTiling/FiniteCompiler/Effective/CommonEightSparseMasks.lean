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

private theorem cycle_plane_zero {N k m : ℕ} {xs : GuardedAssignments} {A : CyclicTile}
    (hA : A∈numericalSlotCycle N k m xs) {f : CyclicPoint} (hf : f∈A) : f.1=0 := by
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

/-- At most one low residue of the numbered layout is nonzero. -/
def slotSparse {k m : ℕ} (s : SlotParameters k m) (n : ℕ) : Prop :=
  ∃ i : SlotRow k m, ∀ j ≠ i, s.layout.lowSize j ∣ n

section
variable {k m : ℕ} (s : SlotParameters k m) (hs : s.prime = rankedSlotPrime k m)

include hs

private theorem slot_sparse_arithmetic {N : ℕ} {A : CyclicTile}
    (hA : A∈numericalArithmeticMasks N k m) {f : CyclicPoint} (hf : f∈A) :
    slotSparse s f.2 := by
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hA
  obtain ⟨g,hg,hgf⟩ := List.mem_flatMap.mp hf
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hgf
  have h := (of_decide_eq_true (List.mem_filter.mp hn).2 :
    n % order ArithmeticMarkers.CommonEight.layout = g.2 % order ArithmeticMarkers.CommonEight.layout ∧
      KernelTest (extraLows k m) n)
  obtain ⟨i,hi⟩ := ArithmeticMarkers.CommonEight.sparse_baseline hB hg
  refine ⟨.inl i,?_⟩
  intro j hj
  rcases j with j|j
  · change ArithmeticMarkers.CommonEight.layout.lowSize j ∣ n
    have he := Nat.ModEq.of_dvd (low_dvd_fixedOrder j) (show n ≡ g.2 [MOD _] from h.1)
    exact Nat.modEq_zero_iff_dvd.mp (he.trans (Nat.modEq_zero_iff_dvd.mpr (hi j (fun e => hj (congrArg Sum.inl e)))))
  · exact Nat.dvd_of_mod_eq_zero (h.2 _ ((s.extraLows_mem hs _).mpr ⟨j,rfl⟩))

private theorem slot_sparse_invariance {N a b : ℕ} {h : Plane} {f : CyclicPoint}
    (hf : f∈numericalSlotInvariance N k m a b h none) (hne : f.1≠0) :
    slotSparse s f.2 := by
  rcases List.mem_append.mp hf with hf|hf
  · obtain ⟨n,_,rfl⟩ := List.mem_map.mp hf
    exact (hne rfl).elim
  · obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hf
    have hc := (of_decide_eq_true (List.mem_filter.mp hn).2 :
      Congruences (numericalLowTargets k m none) n ∧ UsefulZero a b n).1
    refine ⟨.inl 0,fun j _ => Nat.dvd_of_mod_eq_zero ?_⟩
    have hr := congrArg Prod.fst (numericalSlotRow_eq s hs j)
    have hj := (slotRowEquiv k m j).isLt
    rw [slotRowEquiv_val] at hj
    have he : (s.layout.lowSize j,0) ∈ numericalLowTargets k m none := by
      exact List.mem_map.mpr ⟨slotRowNumber j,List.mem_range.mpr hj,by simp [hr]⟩
    simpa using hc _ he

private theorem slot_sparse_local {N p slope : ℕ} {excluded : List ℕ} {A : CyclicTile}
    (hA : A∈numericalLocalMasks N k m p slope excluded) {f : CyclicPoint}
    (hf : f∈A) (hne : f.1≠0) : slotSparse s f.2 := by
  rcases List.mem_cons.mp hA with rfl|hA
  · exact slot_sparse_invariance s hs hf hne
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hA
    rcases List.mem_append.mp hf with hf|hf <;>
      obtain ⟨n,_,rfl⟩ := List.mem_map.mp hf <;> exact (hne rfl).elim

end

private theorem slot_sparse_activation {k N : ℕ} (s : SlotParameters k 1)
    (hs : s.prime = rankedSlotPrime k 1) {A : CyclicTile}
    (hA : A∈numericalSlotActivationMasks N k 1 1) {f : CyclicPoint} (hf : f∈A) :
    slotSparse s f.2 := by
  obtain ⟨g,_,h⟩ := List.mem_flatMap.mp hA
  obtain ⟨d,hd,h⟩ := List.mem_flatMap.mp h
  obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp h
  obtain ⟨hx,hlen⟩ := (selectedPositions_mem 1 (1+1-1) xs).mp hxs
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hlen
  have hx0 : x=0 := by
    have := hx.subset (List.mem_cons_self : x ∈ [x])
    simpa using this
  subst x
  let i : SlotRow k 1 := .inr (.inl (g,⟨d,List.mem_range.mp hd⟩,0))
  obtain ⟨l,_,h⟩ := List.mem_flatMap.mp hf
  obtain ⟨z,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp h
  have hc := of_decide_eq_true (List.mem_filter.mp hn).2
  refine ⟨i,fun j hj => Nat.dvd_of_mod_eq_zero ?_⟩
  have hnum : slotRowNumber j ≠ slotRowNumber i := by
    intro he
    apply hj
    exact (slotRowEquiv k 1).injective (Fin.ext (by simpa only [slotRowEquiv_val] using he))
  have hr := congrArg Prod.fst (numericalSlotRow_eq s hs j)
  have hlt := (slotRowEquiv k 1 j).isLt
  rw [slotRowEquiv_val] at hlt
  have hmem : (s.layout.lowSize j,0) ∈
      ((numberedSlotBatch N k 1 g d [0]).2.2.2.1.map (·,0)) := by
    refine List.mem_map.mpr ⟨s.layout.lowSize j,?_,rfl⟩
    refine List.mem_map.mpr ⟨slotRowNumber j, List.mem_filter.mpr ⟨List.mem_range.mpr hlt,?_⟩,hr⟩
    simpa [selectedNumbers,i,slotRowNumber] using hnum
  have hp := hc _ (List.mem_append_left _ (List.mem_append_right _ hmem))
  simpa using hp

/-- A width-one ternary activation addresses a single low row. All other
masks either have zero planar displacement or have the same support bound. -/
theorem widthOne_mask_sparse {k : ℕ} (s : SlotParameters k 1)
    (hs : s.prime = rankedSlotPrime k 1) (T : LeanWang.TileSet) {N R : ℕ} {A : CyclicTile}
    (hA : A∈numericalKernel N R :: numericalSlotTests T N k 1 1)
    {f : CyclicPoint} (hf : f∈A) (hne : f.1≠0) : slotSparse s f.2 := by
  rcases List.mem_cons.mp hA with rfl|ha
  · obtain ⟨n,_,rfl⟩ := List.mem_map.mp hf
    exact (hne rfl).elim
  · simp only [numericalSlotTests,List.mem_append] at ha
    rcases ha with ((((((ha|ha)|ha)|ha)|ha)|ha)|ha)
    · exact slot_sparse_arithmetic s hs ha hf
    · obtain ⟨i,_,ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      rcases List.mem_append.mp hf with hf|hf <;>
        obtain ⟨n,_,rfl⟩ := List.mem_map.mp hf <;> exact (hne rfl).elim
    · obtain ⟨g,_,ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨d,_,ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨i,_,ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨j,_,ha⟩ := List.mem_flatMap.mp ha
      exact slot_sparse_local s hs ha hf hne
    · obtain ⟨g,_,ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨i,_,ha⟩ := List.mem_flatMap.mp ha
      exact slot_sparse_local s hs ha hf hne
    · exact slot_sparse_activation s hs ha hf
    · obtain ⟨xs,_,hx⟩ := List.mem_flatMap.mp ha
      exact (hne (cycle_plane_zero hx hf)).elim
    · obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp ha
      exact (hne (cycle_plane_zero hp hf)).elim

end TranslationTiling.FiniteCompiler.Packed.CommonEight
