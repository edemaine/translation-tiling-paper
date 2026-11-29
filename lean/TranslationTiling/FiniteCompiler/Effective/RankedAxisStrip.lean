import TranslationTiling.FiniteCompiler.Effective.RankedAxisGuardedDeck
import TranslationTiling.FiniteCompiler.Effective.RankedAxisAssembly
import TranslationTiling.Compiler.RankedAxisGeometryBound
import TranslationTiling.FiniteCompiler.Effective.RankedAxisNumericalActivationProof

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open SharedCoordinates Compiler Compiler.Size Compiler.Effective Compiler.StripLift FiniteCompiler.Effective
open scoped Classical
set_option maxRecDepth 40000
set_option linter.constructorNameAsVariable false
noncomputable section
variable {k m : ℕ} (s : RankedAxisParameters k m)
local instance rankedAxisStripDecEq : DecidableEq (SharedCoordinates.Ambient s.layout) :=
  fun a b => Classical.propDecidable (a = b)

theorem strip_mono_at {H H' : ℕ → ℕ} (h : ∀ i < 17, H i ≤ H' i) {x : Plane}
    (hx : TestSupportAt 35 H x) : TestSupportAt 35 H' x := by
  rcases hx with ⟨ha,hb⟩ | ⟨j,hj,ha,hb⟩
  · exact Or.inl ⟨ha.trans (h 0 (by decide)),hb⟩
  · exact Or.inr ⟨j,hj,ha.trans (h j hj),hb⟩

theorem arithmetic_strip {H : ℕ → ℕ} (hH : ∀ j < 17, arithmeticStripRadii.getD j 0 ≤ H j)
    (F : Finset (SharedCoordinates.Ambient s.layout)) (hF : F ∈ s.arithmeticTiles)
    (v : SharedCoordinates.Ambient s.layout) (hv : v ∈ F) : TestSupportAt 35 H v.1 := by
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hF
  unfold oldTileLift at hv
  obtain ⟨z,hz,hEq⟩ := Finset.mem_map.mp hv
  have hz' := (Finset.mem_product.mp hz).1
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hz'
  have hp' := List.mem_toFinset.mp hp
  apply strip_mono_at hH
  have hh := arithmeticBaseline_strip f hf p hp'
  have hpz : p.1 = z.1.1 := congrArg Prod.fst he
  have hzv : z.1.1 = v.1 := congrArg Prod.fst hEq
  have heq := hpz.trans hzv
  exact heq ▸ hh

set_option linter.constructorNameAsVariable false in
theorem anchor_strip (H : ℕ → ℕ) (F : Finset (SharedCoordinates.Ambient s.layout)) (hF : F ∈ s.anchorTests)
    (v : SharedCoordinates.Ambient s.layout) (hv : v ∈ F) : TestSupportAt 35 H v.1 := by
  obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp hF
  simp only [productInvariance,Finset.mem_union,Finset.mem_filter,Finset.mem_map,
    Finset.mem_univ,true_and] at hv
  have h0 : v.1 = 0 := by
    rcases hv with ⟨h,_⟩ | ⟨⟨a,ha⟩,_,_⟩
    · simp only [productKernel,Finset.mem_filter,Finset.mem_map,Finset.mem_univ,true_and] at h
      obtain ⟨⟨a,ha⟩,_⟩ := h
      exact (congrArg Prod.fst ha).symm
    · exact (congrArg Prod.fst ha).symm
  rw [h0]
  exact Or.inl (by simp)


theorem dependence_strip {Y : Type*} [AddCommGroup Y] {H : ℕ → ℕ}
    (hH : 1 ≤ H 0) (ψ : Factor s.layout →+ Y) (g : Bool) (R : Set (RankedRow k m))
    (F : Finset (SharedCoordinates.Ambient s.layout)) (hF : F ∈ s.dependenceTests ψ g R)
    (v : SharedCoordinates.Ambient s.layout) (hv : v ∈ F) : TestSupportAt 35 H v.1 := by
  rcases List.mem_cons.mp hF with rfl | hb
  · simp only [productInvariance,Finset.mem_union,Finset.mem_filter,Finset.mem_map,
      Finset.mem_univ,true_and] at hv
    rcases hv with ⟨h,_⟩ | ⟨⟨a,ha⟩,_,_⟩
    · simp only [productKernel,Finset.mem_filter,Finset.mem_map,Finset.mem_univ,true_and] at h
      obtain ⟨⟨a,ha⟩,_⟩ := h
      have he : v.1 = 0 := (congrArg Prod.fst ha).symm
      rw [he]
      exact Or.inl (by simp)
    · have he : v.1 = (1,-AxisParameters.slopeNumber g) := (congrArg Prod.fst ha).symm
      rw [he]
      apply Or.inl
      cases g <;> exact ⟨hH,by decide⟩
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    simp only [productInvariance,Finset.mem_union,Finset.mem_filter,Finset.mem_map,
      Finset.mem_univ,true_and] at hv
    have he : v.1 = 0 := by
      rcases hv with ⟨h,_⟩ | ⟨⟨a,ha⟩,_,_⟩
      · simp only [productKernel,Finset.mem_filter,Finset.mem_map,Finset.mem_univ,true_and] at h
        obtain ⟨⟨a,ha⟩,_⟩ := h
        exact (congrArg Prod.fst ha).symm
      · exact (congrArg Prod.fst ha).symm
    rw [he]
    exact Or.inl (by simp)


theorem activation_strip {P : ℕ} (hP : ∀ j, s.prime j ≤ P)
    (g : Bool) (d : Fin k) (c : Fin m → RankedAxis.Cap) [NeZero (count c)]
    (v : SharedCoordinates.Ambient s.layout) (h : v ∈ s.mask g d c) :
    TestSupportAt 35 (fun _ => rankedRadius P m) v.1 := by
  obtain ⟨z,hz⟩ := (s.mem_mask_cases g d c v).mp h
  rw [hz.1]
  have hb : (s.offset g d c z).1.natAbs < s.localOrder g d := s.offset_h_nat_bound g d c z
  refine Or.inr ⟨if g then 0 else 2,by cases g <;> decide,
    hb.le.trans ((ranked_activation_order_le s hP g d).trans (le_max_right ..)),?_⟩
  cases g <;> rfl

end
end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
