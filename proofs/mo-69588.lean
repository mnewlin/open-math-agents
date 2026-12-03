import OMAStatements.S_mo_69588

theorem OMA.solution : type_of% @OMA.S_mo_69588.main := by
  intro J x hJ
  constructor
  · intro h
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have ha : Real.arctan x < 0 := Real.arctan_lt_zero.mpr hx
      have hJa : 0 ≤ J * Real.arctan x := mul_nonneg_of_nonpos_of_nonpos hJ ha.le
      linarith
    · rfl
    · have ha : 0 < Real.arctan x := Real.arctan_pos.mpr hx
      have hJa : J * Real.arctan x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hJ ha.le
      linarith
  · rintro rfl
    simp
