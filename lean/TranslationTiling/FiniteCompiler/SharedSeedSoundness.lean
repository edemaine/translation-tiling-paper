import TranslationTiling.FiniteCompiler.Activation

namespace TranslationTiling.FiniteCompiler

open scoped BigOperators

/-- The seed test cannot be bijective if its observed useful output
depends only on the residue of the spatial input. -/
theorem sharedSeed_not_bijective_of_inactive_of_mass {a b D : ℕ} [NeZero D] [NeZero a] [NeZero b]
    {K S : Type*} [Fintype K] [Nonempty K] [Fintype S]
    (hs : Fintype.card S = D)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hn : ¬ ∃ u v : ℕ, D = b*u+a*v)
    (q : S → ZMod a × ZMod b)
    (f : (K × ShiftIndex a b) × S → ((ZMod a × ZMod b) × K) × ZMod D)
    (hf : ∀ j, (f j).1.1 = q j.2 + shift a b j.1.2) :
    ¬ Function.Bijective f := by
  classical
  intro hbij
  let Q : ZMod a × ZMod b → ℕ := fun c => ∑ s, if q s = c then 1 else 0
  have hmass : (∑ c, Q c) = D := by
    unfold Q
    rw [Finset.sum_comm]
    simp [hs]
  have hcov (c : ZMod a × ZMod b) :
      (∑ δ : ShiftIndex a b, Q (c-shift a b δ)) = D := by
    have hcount := sum_firstFirstCoordinate_of_bijective f hbij c
    simp_rw [hf,← eq_sub_iff_add_eq] at hcount
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hcount
    change (∑ _ : K, ∑ δ : ShiftIndex a b, Q (c-shift a b δ)) = _ at hcount
    have he : Fintype.card K * (∑ δ : ShiftIndex a b, Q (c-shift a b δ)) =
        Fintype.card K * D := by
      simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,ZMod.card] using hcount
    exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos he
  obtain ⟨u,v,hsep⟩ := histogram_separable Q
    (mixedDifferenceZero_of_shift_sum ha hb Q hmass hcov)
  exact hn ⟨_,_,hmass.symm.trans (histogram_mass_eq Q u v hsep)⟩

theorem sharedSeed_not_bijective_of_inactive {a b : ℕ} [NeZero a] [NeZero b]
    {K S : Type*} [Fintype K] [Nonempty K] [Fintype S]
    (hs : Fintype.card S = 1225)
    (hab : (a = 2 ∧ b = 1229) ∨ (a = 3 ∧ b = 773))
    (q : S → ZMod a × ZMod b)
    (f : (K × ShiftIndex a b) × S → ((ZMod a × ZMod b) × K) × ZMod 1225)
    (hf : ∀ j, (f j).1.1 = q j.2 + shift a b j.1.2) :
    ¬ Function.Bijective f := by
  apply sharedSeed_not_bijective_of_inactive_of_mass hs _ _ _ q f hf
  · rcases hab with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  · rcases hab with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  · rintro ⟨u,v,h⟩
    rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

end TranslationTiling.FiniteCompiler
