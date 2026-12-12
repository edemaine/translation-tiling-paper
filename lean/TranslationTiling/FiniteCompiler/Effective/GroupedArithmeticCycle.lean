import TranslationTiling.FiniteCompiler.ProductCycle

namespace TranslationTiling.FiniteCompiler.SharedCoordinates

open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000

variable {I : Type*} [Fintype I] (L : Layout I) [Fintype (Factor L)]
  {N : I → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)]
  {t : ℕ} [NeZero t] (cyc : ZMod t ↪ I) (U : ∀ j, AddSubgroup (Low L (cyc j)))
  (step : ∀ j, U j)

/-- Independent physical rows can realize any tuple of their selected projections
at any prescribed base address. -/
theorem selectedReads_surjective {J : Type*} (place : J ↪ I)
    {Y : J → Type*} [∀ j, AddCommGroup (Y j)]
    (read : ∀ j, (ZMod (L.firstSize (place j)) × ZMod (L.secondSize (place j))) →+ Y j)
    (onto : ∀ j, Function.Surjective (read j)) :
    Function.Surjective (fun v : Ambient L =>
      (baseProjection L v,fun j => read j (privateUseful L (place j) v.2))) := by
  rintro ⟨x,y⟩
  let out (i : I) : ZMod (L.firstSize i) × ZMod (L.secondSize i) :=
    if h : ∃ j, place j = i then h.choose_spec ▸ (onto h.choose (y h.choose)).choose else 0
  let o : Outputs L := ⟨0,fun _ => out,0⟩
  refine ⟨point L o x,Prod.ext (baseProjection_point L o x) (funext fun j => ?_)⟩
  change read j (out (place j)) = y j
  have hj : ∃ k, place k = place j := ⟨j,rfl⟩
  dsimp only [out]
  rw [dif_pos hj]
  have aux (k : J) (he : place k = place j) : read j (he ▸ (onto k (y k)).choose) = y j := by
    obtain rfl := place.injective he
    exact (onto k (y k)).choose_spec
  exact aux _ _

/-- Two addresses have the same values outside the rows of this test. -/
def Frozen (a b : ∀ i, Low L i) : Prop :=
  ∀ i, (∀ j, cyc j ≠ i) → a i = b i

/-- Only reads on the cycle need independent CRT factors. Other rows may reuse them.
Their low coordinates are parameters in the selected response functions. -/
theorem productCycle_frozen_iff
    (span : ∀ j u, u ∈ U j → ∃ n : ℕ, n • (step j : Low L (cyc j)) = u)
    (obs : Factor L →+ (∀ i, N i))
    (target : Function.Surjective (fun v : Ambient L => (baseProjection L v,fun j => obs v.2 (cyc j))))
    (o : Outputs L) (g : Plane → (∀ i, Low L i) → ∀ j, Low L (cyc j) → N (cyc j))
    (locality : ∀ x a b, Frozen L cyc a b → ∀ j, obs (point L o (x,b)).2 (cyc j) = g x a j (b (cyc j))) :
    Tiles (productCycle L cyc U step obs) (Set.range (point L o)) ↔
      ∀ x a, ∃ j, ¬ DigitActive (g x a j) (U j) := by
  let obs' : Ambient L →+ (∀ j, N (cyc j)) :=
    AddMonoidHom.pi fun j => ((Pi.evalAddMonoidHom _ (cyc j)).comp obs).comp (AddMonoidHom.snd ..)
  let offset (e : ∀ j, N (cyc j)) : ∀ i, Low L i :=
    cycleExtend cyc fun j => ((cycleGeneratorMaps cyc U step j (e (j-1))) : Low L (cyc j))
  have hF (z : Ambient L) : z ∈ productCycle L cyc U step obs ↔ baseProjection L z = (0,offset (obs' z)) :=
    mem_productCycle L cyc U step obs z
  rw [tiles_offset_iff_permutation (baseProjection L) obs' (point L o) (baseProjection_point L o)
      target (fun e => (0,offset e)) _ hF]
  let idC : ZMod t ↪ ZMod t := ⟨fun j => j,fun _ _ h => h⟩
  let d := cycleGeneratorMaps (M := fun j => Low L (cyc j)) (N := fun j => N (cyc j)) idC U step
  have hm (x : Plane) (a b : ∀ i, Low L i) (hab : Frozen L cyc a b) :
      (fun e => e + obs' (point L o ((x,b)-(0,offset e)))) =
        cycleMap idC U d (g x a) (fun j => b (cyc j)) := by
    funext e j
    have hf : Frozen L cyc a (b-offset e) := by
      intro i hi
      change a i = b i - cycleExtend cyc _ i
      rw [cycleExtend_eq_zero _ _ hi,sub_zero,hab i hi]
    have h := locality x a (b-offset e) hf j
    change e j + obs (point L o (x-0,b-offset e)).2 (cyc j) = _
    rw [sub_zero,h]
    have hm' := (cycleMap_apply_cycle (M := fun j => Low L (cyc j)) (N := fun j => N (cyc j))
      idC U d (g x a) (fun j => b (cyc j)) e j).symm
    change e j + g x a j (b (cyc j) - ↑(d j (e (j-1)))) =
      cycleMap idC U d (g x a) (fun j => b (cyc j)) e j at hm'
    change e j + g x a j (b (cyc j) - offset e (cyc j)) = _
    rw [show offset e (cyc j) = (d j (e (j-1)) : Low L (cyc j)) from cycleExtend_apply cyc _ j]
    exact hm'
  have criterion (x : Plane) (a : ∀ i, Low L i) :
      (∀ k, Function.Bijective (cycleMap idC U d (g x a) k)) ↔
        ∃ j, ¬ DigitActive (g x a j) (U j) := by
    exact cycleMap_generator_bijective_iff (M := fun j => Low L (cyc j)) (N := fun j => N (cyc j))
      idC U step span (g x a)
  constructor
  · intro h x a
    apply (criterion x a).mp
    intro k
    let b := a + cycleExtend cyc (fun j => k j - a (cyc j))
    have hab : Frozen L cyc a b := by
      intro i hi
      simp [b,cycleExtend_eq_zero _ _ hi]
    have hb : (fun j => b (cyc j)) = k := by funext j; simp [b]
    have hh := h (x,b)
    rw [hm x a b hab,hb] at hh
    exact hh
  · rintro h ⟨x,b⟩
    rw [hm x b b (fun _ _ => rfl)]
    exact (criterion x b).mpr (h x b) _

end
end TranslationTiling.FiniteCompiler.SharedCoordinates
