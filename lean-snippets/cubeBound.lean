noncomputable def cubeBound (n : ℕ) : ℝ :=
  if n ≤ 1 then 2^1075 else
    (n + 2) ^ (2.303623 * (Real.logb 2 (Real.logb 2 (n + 2)) +
      Real.logb 2 (Real.logb 2 (Real.logb 2 (n + 2)))) + 180) * (2 : ℝ) ^ 858
