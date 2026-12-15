noncomputable def cubeBound (n : ℕ) : ℝ :=
  if n ≤ 1 then 2^747 else
    (n + 2) ^ (2.303623 * (Real.logb 2 (Real.logb 2 (n + 2)) +
      Real.logb 2 (Real.logb 2 (Real.logb 2 (n + 2)))) + 101) * (2 : ℝ) ^ 710
