import OMAStatements.S_mo_180963

theorem OMA.solution : type_of% @OMA.S_mo_180963.main := by
  intro n
  constructor <;> intro h
  · have hn : n = 2 * (n / 2) := by omega
    rw [hn]
    have h4 : (2 * (n / 2)) ^ 2 + 1 = 4 * ((n / 2) * (n / 2)) + 1 := by ring
    rw [h4]
    omega
  · have hn : n = 2 * (n / 2) + 1 := by omega
    rw [hn]
    have h4 : (2 * (n / 2) + 1) ^ 2 + 1 = 4 * ((n / 2) * (n / 2) + (n / 2)) + 2 := by ring
    rw [h4]
    omega
