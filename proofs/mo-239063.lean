import OMAStatements.S_mo_239063

theorem OMA.solution : type_of% @OMA.S_mo_239063.main := by
  intro p A _ _ D x
  have hpow : ∀ n : ℕ, D (x ^ n) = (n : A) * (x ^ (n - 1) * D x) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, D.leibniz, ih]
      cases k with
      | zero => simp [smul_eq_mul]
      | succ m =>
        simp only [Nat.succ_sub_one, pow_succ, Nat.cast_succ, smul_eq_mul]
        ring
  rw [hpow p, CharP.cast_eq_zero, zero_mul]
