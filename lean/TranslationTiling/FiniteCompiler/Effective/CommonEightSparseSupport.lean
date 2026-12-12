import TranslationTiling.FiniteCompiler.Effective.CommonArithmeticCorrectness
import TranslationTiling.FiniteCompiler.Effective.CommonSlotNumericalLift

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonEight

open Compiler Compiler.Effective FiniteCompiler.Effective SharedCoordinates Packed

set_option maxRecDepth 12000

/-- Outside a single row, every low coordinate at this height is zero. -/
def sparseSupport (n : ℕ) : Prop :=
  ∃ i : Row, ∀ j : Row, j≠i → layout.lowSize j∣n

private theorem sparse_of_kernel {i : Row} {n : ℕ}
    (h : KernelTest (otherLows i) n) : sparseSupport n :=
  ⟨i,fun j hj => Nat.dvd_of_mod_eq_zero (h _ ((otherLows_mem i _).mpr ⟨j,hj,rfl⟩))⟩

private theorem sparse_of_zero {n : ℕ} (h : KernelTest lowList n) : sparseSupport n :=
  ⟨0,fun j _ => Nat.dvd_of_mod_eq_zero (h _ ((lowList_mem _).mpr ⟨j,rfl⟩))⟩

private theorem sparse_ownCode {i : Row} {h : Plane} {j : Option Row} {f : CyclicPoint}
    (hf : f∈ownCode i h j) : sparseSupport f.2 := by
  unfold ownCode invarianceCodes at hf
  rcases List.mem_append.mp hf with hzero|hdisp
  · obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hzero
    exact sparse_of_zero (of_decide_eq_true (List.mem_filter.mp hn).2 :
      KernelTest lowList n ∧ ¬UsefulZero _ _ _).1
  · obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hdisp
    have hc : Congruences (lowCodes j) n :=
      (of_decide_eq_true (List.mem_filter.mp hn).2 : Congruences (lowCodes j) n ∧ UsefulZero _ _ _).1
    cases j with
    | none =>
      refine ⟨0,fun k _ => Nat.dvd_of_mod_eq_zero ?_⟩
      have ht := hc _ ((lowCodes_spec none _).mpr ⟨k,rfl⟩)
      simpa only [lowVector_none,Pi.zero_apply,ZMod.val_zero,Nat.zero_mod] using ht
    | some j =>
      refine ⟨j,fun k hk => Nat.dvd_of_mod_eq_zero ?_⟩
      have ht := hc _ ((lowCodes_spec (some j) _).mpr ⟨k,rfl⟩)
      simpa only [lowVector_some,Function.update_of_ne hk,Pi.zero_apply,ZMod.val_zero,Nat.zero_mod] using ht

private theorem sparse_rowActivation {i : Ordinary} {f : CyclicPoint}
    (hf : f∈rowActivation i) : sparseSupport f.2 := by
  unfold rowActivation numericalSlotActivation at hf
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hf
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp ha
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hb
  have h := of_decide_eq_true (List.mem_filter.mp hn).2
  refine sparse_of_kernel (i:=ordinaryRow i) ?_
  intro r hr
  have hmem : (r,0)∈(otherLows (ordinaryRow i)).map (·,0) := List.mem_map.mpr ⟨r,hr,rfl⟩
  have hc := h (r,0) (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hmem))))
  simpa only [Nat.zero_mod] using hc

private theorem sparse_seed {i : Fin 2} {f : CyclicPoint} (hf : f∈seedRaw i) :
    sparseSupport f.2 := by
  unfold seedRaw CommonVerticalSeed.raw at hf
  obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp hf
  unfold activationBatchCodes at hp
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hp
  have h := of_decide_eq_true (List.mem_filter.mp hn).2
  exact sparse_of_kernel (i:=seedRow i) h.2.2.2.1

theorem sparse_baseline {A : CyclicTile} (hA : A∈baseline) {f : CyclicPoint} (hf : f∈A) :
    sparseSupport f.2 := by
  simp only [baseline,baselineWith,dependenceMasks,List.mem_append] at hA
  rcases hA with ((((h|h)|h)|h)|h)
  · unfold lowMasks at h
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact sparse_ownCode hf
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact sparse_ownCode (show f∈ownCode .. from hf)

  · unfold seedMasks at h
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with he|he
    · exact sparse_ownCode (i:=seedRow i) (h:=(1,0)) (j:=none) (he ▸ hf)
    · exact sparse_ownCode (i:=seedRow i) (h:=(0,35)) (j:=none) (he ▸ hf)
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    exact sparse_rowActivation (f:=p) hp
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact sparse_seed hf

end TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonEight
