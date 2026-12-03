import OMAStatements.S_mo_371425

theorem OMA.solution : type_of% @OMA.S_mo_371425.main := by
  intro p r hr
  rw [Metric.diam_ball_eq p hr.le]
  exact mul_div_cancel_right₀ 2 hr.ne'
