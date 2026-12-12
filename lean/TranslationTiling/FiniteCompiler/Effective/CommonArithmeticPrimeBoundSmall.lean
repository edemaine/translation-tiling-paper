import TranslationTiling.FiniteCompiler.Effective.CommonArithmeticPrimeBound

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonEight
open SharedCoordinates
set_option maxRecDepth 20000

theorem prime_bound_1024 : Effective.PrimeBound (order layout) 1024 := by
  rw [order_eq]
  have hd : fullOrder ∣ (primeFactors ++ primeFactors).prod := by decide +kernel
  have hh : ∀ q ∈ primeFactors, 0 < q ∧ q ≤ 1024 := by decide +kernel
  intro p _
  by_cases hp : p.Prime
  · right
    by_cases h : p ∣ fullOrder
    · right
      obtain ⟨q,hq,hpq⟩ := hp.prime.dvd_prod_iff.mp (h.trans hd)
      have he := hh q (by simpa using hq)
      exact (Nat.le_of_dvd he.1 hpq).trans he.2
    · exact Or.inl h
  · exact Or.inl hp

end TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonEight
