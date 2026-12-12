import TranslationTiling.FiniteCompiler.SharedDependence

namespace TranslationTiling.FiniteCompiler.SharedCoordinates

open scoped Classical

section Dependence

variable {I Y : Type*} [Fintype I] [DecidableEq I] (L : Layout I)

/-- Independence from the lows outside a set follows by testing their
generators individually. -/
theorem factor_selected_lows (f : Base L → Y) (S : Set I)
    (h : ∀ j ∉ S, ∀ v, f (v - lowStep L j) = f v)
    (x : Plane) (u v : ∀ i, Low L i) (hkeep : ∀ j ∈ S, u j = v j) :
    f (x,u) = f (x,v) := by
  have hset (A : Finset I) : f (x,A.piecewise u v) = f (x,v) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert j A hj ih =>
      rw [Finset.piecewise_insert]
      by_cases hS : j ∈ S
      · have huv : A.piecewise u v j = u j := by
          by_cases hmem : j ∈ A <;> simp [Finset.piecewise,hmem,hkeep j hS]
        rw [← huv,Function.update_eq_self]
        exact ih
      · let w := A.piecewise u v
        obtain ⟨a,ha⟩ := ZMod.intCast_surjective (w j - u j)
        have he : (x,Function.update w j (u j)) = (x,w) - a • lowStep L j := by
          refine Prod.ext (by simp [lowStep]) (funext fun t => ?_)
          by_cases ht : t = j
          · subst t
            simp [lowStep,zsmul_eq_mul,ha]
          · simp [lowStep,ht]
        have hp : Function.Periodic f (lowStep L j) := fun b => by
          simpa using (h j hS (b+lowStep L j)).symm
        change f (x,Function.update w j (u j)) = _
        rw [he,hp.sub_zsmul_eq a]
        exact ih
  simpa using hset Finset.univ

end Dependence
end TranslationTiling.FiniteCompiler.SharedCoordinates
