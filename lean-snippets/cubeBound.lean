noncomputable def cubeBound (n : ℕ) : ℝ :=
  if n ≤ 1 then 2^2055 else
    (n + 2) ^ (4.607245 * (Real.logb 2 (Real.logb 2 (n + 2)) +
      Real.logb 2 (Real.logb 2 (Real.logb 2 (n + 2)))) + 169) * (2 : ℝ) ^ 1852
