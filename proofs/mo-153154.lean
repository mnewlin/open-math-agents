import OMAStatements.S_mo_153154

theorem OMA.solution : type_of% @OMA.S_mo_153154.main := by
  intro n C hn hC h
  have hsq : (n ^ 2 / 2) ^ 2 ≤ (C * Real.sqrt (n ^ 3)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h 2
  have hn3 : 0 ≤ n ^ 3 := by positivity
  rw [mul_pow, Real.sq_sqrt hn3] at hsq
  have hn3_pos : 0 < n ^ 3 := by positivity
  have hdiff : 0 ≤ n ^ 3 * (4 * C ^ 2 - n) := by linarith
  have : 0 ≤ 4 * C ^ 2 - n := nonneg_of_mul_nonneg_right hdiff hn3_pos
  linarith
