import TranslationTiling.FiniteCompiler.Effective.SlotCRT
import TranslationTiling.FiniteCompiler.SelectedLowDependence

namespace TranslationTiling.FiniteCompiler.SharedCoordinates

open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I] (L : Layout I)
variable [Fintype (Factor L)]

/-- The kernel graph test in product coordinates. -/
def productKernel : Finset (Ambient L) :=
  (Finset.univ.map ⟨fun a : Factor L => ((0 : Plane),a),
    fun _ _ h => congrArg Prod.snd h⟩).filter (fun v => baseProjection L v = 0)

theorem mem_productKernel (v : Ambient L) :
    v ∈ productKernel L ↔ baseProjection L v = 0 := by
  simp only [productKernel,Finset.mem_filter,Finset.mem_map,Finset.mem_univ,true_and]
  constructor
  · exact And.right
  · intro h
    exact ⟨⟨v.2,Prod.ext (congrArg Prod.fst h).symm rfl⟩,h⟩

theorem productKernel_iff (A : Set (Ambient L)) :
    Tiles (productKernel L) A ↔ ∃ o : Outputs L, Set.range (point L o) = A := by
  rw [tiles_kernel_iff_unique_fibre _ (baseProjection_surjective L) _ (mem_productKernel L)]
  constructor
  · intro hf
    let a (x : Base L) : A := (hf x).choose
    have ha (x : Base L) : baseProjection L (a x) = x := (hf x).choose_spec.1
    refine ⟨outputsOfSection L (fun x => a x) ha,?_⟩
    ext v
    simp only [Set.mem_range,point_outputsOfSection]
    constructor
    · rintro ⟨x,rfl⟩
      exact (a x).property
    · intro hv
      exact ⟨baseProjection L v,congrArg Subtype.val ((hf _).choose_spec.2 ⟨v,hv⟩ rfl).symm⟩
  · rintro ⟨o,rfl⟩ x
    refine ⟨⟨point L o x,⟨x,rfl⟩⟩,baseProjection_point L o x,?_⟩
    rintro ⟨v,⟨y,rfl⟩⟩ h
    change baseProjection L (point L o y) = x at h
    rw [baseProjection_point] at h
    subst y
    rfl

variable {Y : Type*} [AddCommGroup Y]

/-- The useful-coordinate invariance test for an arbitrary base shift. -/
def productInvariance (ψ : Factor L →+ Y) (σ : Base L) : Finset (Ambient L) :=
  (productKernel L).filter (fun v => ψ v.2 ≠ 0) ∪
  ((Finset.univ.map ⟨fun a : Factor L => (σ.1,a),
    fun _ _ h => congrArg Prod.snd h⟩).filter
      (fun v => baseProjection L v = σ ∧ ψ v.2 = 0))

theorem productInvariance_iff (ψ : Factor L →+ Y) (σ : Base L) (o : Outputs L) :
    Tiles (productInvariance L ψ σ) (Set.range (point L o)) ↔
      ∀ x, ψ (point L o (x-σ)).2 = ψ (point L o x).2 := by
  apply tiles_invariance_iff (baseProjection L) (ψ.comp (AddMonoidHom.snd _ _)) _ (baseProjection_point L o)
  intro v
  simp only [productInvariance,Finset.mem_union,Finset.mem_filter,mem_productKernel,
    AddMonoidHom.comp_apply,Finset.mem_map,Finset.mem_univ,true_and]
  apply or_congr_right
  constructor
  · exact And.right
  · intro h
    exact ⟨⟨v.2,Prod.ext (congrArg Prod.fst h.1).symm rfl⟩,h⟩

end
end TranslationTiling.FiniteCompiler.SharedCoordinates
