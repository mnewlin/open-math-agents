import OMAStatements.S_mo_225548

theorem OMA.solution : type_of% @OMA.S_mo_225548.main := by
  intro k z hz
  have hmul : ((1 + k ^ 2 : ℝ) : ℂ) * z ^ 2 = 1 := by
    push_cast
    linear_combination hz
  have him := congrArg Complex.im hmul
  have hre := congrArg Complex.re hmul
  simp only [sq, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, zero_add, Complex.one_im, Complex.one_re] at him hre
  have h2 : (1 + k ^ 2) * (z.re * z.im) = 0 := by linarith
  have hk : (1 + k ^ 2 : ℝ) ≠ 0 := by positivity
  have hzi0 : z.re * z.im = 0 := (mul_eq_zero.mp h2).resolve_left hk
  rcases mul_eq_zero.mp hzi0 with hzr | hzi
  · rw [hzr, zero_mul, zero_sub] at hre
    nlinarith [sq_nonneg z.im, sq_nonneg (k * z.im)]
  · exact hzi
