noncomputable def cubeBound (n : ℕ) : ℝ :=
  if n ≤ 1 then 2^604 else
    (n + 2) ^ (2.303623 * (Real.logb 2 (Real.logb 2 (n + 2)) +
      Real.logb 2 (Real.logb 2 (Real.logb 2 (n + 2)))) + 88) * (2 : ℝ) ^ 581
