import TranslationTiling.FiniteCompiler.Activation

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonVerticalSeed

/-- Even without observing the shared marker, the first component must vary
with the low digit. Separable histograms have equal row sums modulo 41.
Each row sum would be 47 times a phase count between 0 and 35. -/
theorem varying {a : ℕ} [NeZero a] (ha : 2 ≤ a) (hd : ¬ a ∣ 47*35)
    (q : ZMod 47 → ZMod 35 → ZMod a × ZMod 41)
    (f : (ZMod 47 × ShiftIndex a 41) × ZMod 35 → ((ZMod a × ZMod 41) × ZMod 47) × ZMod 35)
    (hf : ∀ j, (f j).1.1 = q j.1.1 j.2 + shift a 41 j.1.2)
    (hbij : Function.Bijective f) (hq : ∀ l s, (q l s).1 = (q 0 s).1) : False := by
  classical
  let Q (c : ZMod a × ZMod 41) := ∑ l, ∑ s, if q l s = c then 1 else (0 : ℕ)
  have hmass : (∑ c, Q c) = 47*35 := by
    unfold Q
    rw [Finset.sum_comm]
    simp_rw [show ∀ l, (∑ c, ∑ s, if q l s = c then 1 else (0 : ℕ)) = 35 by
      intro l; rw [Finset.sum_comm]; simp]
    simp
  have hcov (c : ZMod a × ZMod 41) :
      (∑ δ : ShiftIndex a 41, Q (c-shift a 41 δ)) = 47*35 := by
    have hcount := sum_firstFirstCoordinate_of_bijective f hbij c
    simp_rw [hf,← eq_sub_iff_add_eq] at hcount
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm,ZMod.card,ZMod.card] at hcount
    exact hcount
  obtain ⟨u,v,hsep⟩ := histogram_separable Q
    (mixedDifferenceZero_of_shift_sum ha (by decide) Q hmass hcov)
  let N (x : ZMod a) := ∑ s, if (q 0 s).1=x then 1 else (0:ℕ)
  have hN (x : ZMod a) : N x ≤ 35 := by
    apply le_trans (b:=∑ _ : ZMod 35, (1:ℕ))
    · exact Finset.sum_le_sum fun s _ => by split <;> decide
    · simp
  have row (x : ZMod a) : 41*u x + (∑ y, v y) = 47*N x := by
    calc
      _ = ∑ y, Q (x,y) := by simp [hsep,Finset.sum_add_distrib]
      _ = ∑ _ : ZMod 47, N x := by
        unfold Q
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        by_cases he : (q 0 s).1=x <;> simp [Prod.ext_iff,hq,he]
      _ = _ := by simp
  have he (x : ZMod a) : u x = u 0 := by
    have hr := row x
    have hr₀ := row 0
    have hx := hN x
    have hz := hN 0
    have hm : (N x : ℤ) - N 0 = 41 * (7*((u x : ℤ)-u 0)-8*((N x : ℤ)-N 0)) := by omega
    omega
  apply hd
  rw [← hmass, Fintype.sum_prod_type]
  simp_rw [hsep, he]
  simp

end TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonVerticalSeed
