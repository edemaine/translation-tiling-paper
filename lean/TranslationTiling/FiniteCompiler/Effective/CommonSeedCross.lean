import TranslationTiling.FiniteCompiler.Effective.CommonSeedSquare
import TranslationTiling.FiniteCompiler.Effective.CommonSeedInverse

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonVerticalSeed

noncomputable section

private theorem recover {G : Type*} [AddCommGroup G] {x u v f g h k : G}
    (he : u+f = v+g) (hq : u+(x-(h-f)) = v+(x-(k-g))) : h=k := by
  calc
    h = (u+f)+x-(u+(x-(h-f))) := by abel
    _ = k := by rw [he,hq]; abel

/-- On the opposite active phase, recover the first index from the phase and
the small useful component. The block type determines which second index to use. -/
theorem cross {A B : Type*} {c : ℕ} (t : Fin 2)
    (D : LabeledBlocks (ZMod 47) A B c 41)
    {x i j : ℤ} {d e : Δ t} {u v : ZMod 47} {s z : ZMod (a t)}
    (hi : (i : ZMod (a t)) = (shifts t).rhoA d)
    (hj : (j : ZMod (a t)) = (shifts t).rhoA e)
    (hi' : (i : ZMod 41) = (shifts t).rhoB d)
    (hj' : (j : ZMod 41) = (shifts t).rhoB e)
    (h₀ : (i : ZMod c) = 0) (h₁ : (j : ZMod c) = 0)
    (hu : s + ((shifts t).e d).1 = z + ((shifts t).e e).1)
    (hw : (D.C u).2 + ((shifts t).e d).2 = (D.C v).2 + ((shifts t).e e).2)
    (hh : D.T (x-i) u = D.T (x-j) v)
    (hs : s + ((x-i : ℤ) : ZMod (a t)) = z + ((x-j : ℤ) : ZMod (a t))) :
    d=e ∧ u=v := by
  rw [Int.cast_sub, Int.cast_sub, hi, hj] at hs
  have h : (square t d).1 = (square t e).1 := recover hu hs
  have hq := congrArg D.decode hh
  rw [LabeledBlocks.decode_T,LabeledBlocks.decode_T] at hq
  unfold LabeledBlocks.C at hw
  suffices d=e by
    subst e
    refine ⟨rfl,D.decode.injective ?_⟩
    cases hl : D.decode u <;> cases hr : D.decode v <;>
      simp [hl,hr,LabeledBlocks.labelRotation,Int.cast_sub,h₀,h₁,hi',hj'] at hq ⊢ <;> exact Prod.ext hq.1 hq.2
  cases hl : D.decode u <;> cases hr : D.decode v <;>
    simp [hl,hr,LabeledBlocks.labelRotation,Int.cast_sub,h₀,h₁,hi',hj'] at hq hw
  · apply (shifts t).orderA.injective
    exact Prod.ext hw h
  · apply square_inj t
    exact Prod.ext h (recover hw hq.2)

end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonVerticalSeed
