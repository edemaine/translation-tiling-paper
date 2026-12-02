import TranslationTiling.FiniteCompiler.ReservedStripLift
import TranslationTiling.Compiler.Consolidation

namespace TranslationTiling.Compiler.StripLift
open Rails.Strips Compiler.Effective FiniteCompiler.Effective
open scoped Classical
noncomputable section

def shearPlane (p : Plane) : Plane := (p.1,p.2+3*p.1)

def shearData (d : CyclicTileData) : CyclicTileData :=
  (d.1,d.2.map fun f => (shearPlane f.1,f.2))

private def shearEquiv (Q : ℕ) : Plane × ZMod Q ≃+ Plane × ZMod Q where
  toFun x := (shearPlane x.1,x.2)
  invFun x := ((x.1.1,x.1.2-3*x.1.1),x.2)
  left_inv x := by
    rcases x with ⟨⟨a,b⟩,c⟩
    simp [shearPlane]
  right_inv x := by
    rcases x with ⟨⟨a,b⟩,c⟩
    simp [shearPlane]
  map_add' x y := by
    rcases x with ⟨⟨a,b⟩,c⟩
    rcases y with ⟨⟨d,e⟩,f⟩
    simp [shearPlane,mul_add]
    ring

theorem shearData_set (d : CyclicTileData) :
    cyclicTileSet (shearData d).1 (shearData d).2 =
      (cyclicTileSet d.1 d.2).image (shearEquiv d.1) := by
  change ((d.2.map fun f => (shearPlane f.1,f.2)).toFinset.image (cyclicPoint d.1)) =
    (cyclicTileSet d.1 d.2).image (shearEquiv d.1)
  ext x
  simp only [cyclicTileSet,Finset.mem_image,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨f',⟨f,hf,rfl⟩,he⟩
    exact ⟨cyclicPoint d.1 f,⟨f,hf,rfl⟩,he⟩
  · rintro ⟨g,⟨f,hf,rfl⟩,he⟩
    exact ⟨(shearPlane f.1,f.2),⟨f,hf,rfl⟩,he⟩

theorem shearData_tiling (d : CyclicTileData) :
    (∃ A : Set (Plane × ZMod d.1), FiniteCompiler.Tiles (cyclicTileSet d.1 d.2) A) ↔
      ∃ A : Set (Plane × ZMod (shearData d).1),
        FiniteCompiler.Tiles (cyclicTileSet (shearData d).1 (shearData d).2) A := by
  rw [shearData_set]
  exact exists_covers_image_iff (shearEquiv d.1) (cyclicTileSet d.1 d.2)

theorem shearData_card (d : CyclicTileData) :
    (cyclicTileSet (shearData d).1 (shearData d).2).card = (cyclicTileSet d.1 d.2).card := by
  exact (congrArg Finset.card (shearData_set d)).trans
    (Finset.card_image_of_injective _ (shearEquiv d.1).injective)

theorem shearData_column (d : CyclicTileData) (U : ℕ) (h : HasForwardColumn d U) :
    HasForwardColumn (shearData d) U := by
  intro z
  obtain ⟨v,hv,hvu,hm⟩ := h z
  refine ⟨v,hv,hvu,?_⟩
  rw [shearData_set]
  exact Finset.mem_image.mpr ⟨_,hm,rfl⟩

theorem shearData_support (d : CyclicTileData) (M : ℕ) (H : ℕ → ℕ)
    (h : ∀ f∈d.2, TestSupportAt M H f.1) :
    ∀ f∈(shearData d).2, OrientedSupport M H shearSlope f.1 := by
  intro f hf
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  obtain ⟨s,hs,hx,hy⟩ := orientedSupport_standard (h g hg)
  refine ⟨s,hs,hx,?_⟩
  change (g.1.2+3*g.1.1+shearSlope s*g.1.1).natAbs ≤ _
  rw [show g.1.2+3*g.1.1+shearSlope s*g.1.1=g.1.2+s*g.1.1 by unfold shearSlope; ring]
  exact hy

@[fun_prop] theorem shearData_primrec : Primrec shearData := by
  unfold shearData shearPlane
  fun_prop

end
end TranslationTiling.Compiler.StripLift
