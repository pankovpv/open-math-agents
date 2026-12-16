import OMAStatements.S_oeis_a053532

open OMA.S_oeis_a053532 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a053532.main := by
  have key (k : ℕ) : 2 * ((Nat.centralBinom (k + 1) : ℚ) / 4 ^ (k + 1) * ((k : ℚ) + 1)) =
      (2 * (k : ℚ) + 1) * (Nat.centralBinom k / 4 ^ k) := by
    have hc : ((k : ℚ) + 1) * Nat.centralBinom (k + 1) = 2 * (2 * (k : ℚ) + 1) * Nat.centralBinom k := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    rw [show (Nat.centralBinom (k + 1) : ℚ) = 2 * (2 * (k : ℚ) + 1) * Nat.centralBinom k / ((k : ℚ) + 1) by
      rw [eq_div_iff (by positivity)]; linarith, pow_succ]
    field_simp; ring
  have hY : (C 2 - C 2 * X) * derivative ℚ Y = Y := by
    ext n
    rw [show (C 2 - C 2 * X) * derivative ℚ Y = C 2 * derivative ℚ Y - C 2 * (X * derivative ℚ Y) by ring,
      map_sub, coeff_C_mul, coeff_C_mul]
    rcases n with _ | m
    · rw [coeff_zero_X_mul, coeff_derivative]; simp only [Y, coeff_mk]; linear_combination key 0
    · rw [coeff_succ_X_mul, coeff_derivative, coeff_derivative]; simp only [Y, coeff_mk]
      have h1 := key (m + 1); push_cast at h1 ⊢; linear_combination h1
  have dP : derivative ℚ P = C (-1 / 2) * (1 + X + X ^ 2) := by
    have h6 : (C (1 / 12) : ℚ⟦X⟧) * 6 = C (1 / 2) := by rw [← map_ofNat C 6, ← map_mul]; norm_num
    unfold P; simp only [pow_succ, pow_zero, mul_one, map_add, ← map_ofNat C, derivative_C, derivative_X,
      Derivation.leibniz, smul_eq_mul, mul_zero, zero_add, add_zero]
    simp only [map_ofNat]; norm_num; linear_combination -(1 + X + X ^ 2) * h6
  have hg : (C 2 - C 2 * X) * derivative ℚ egf = X ^ 3 * egf := by
    have dE : derivative ℚ E = E * derivative ℚ P := by
      unfold E; rw [derivative_subst (HasSubst.of_constantCoeff_zero' (by simp [P])), derivative_exp]
    have hP2 : (C 2 - C 2 * X) * derivative ℚ P = X ^ 3 - 1 := by
      have hcc : (C 2 : ℚ⟦X⟧) * C (-1 / 2) = -1 := by rw [← map_mul]; norm_num
      rw [dP]; linear_combination (1 - X ^ 3) * hcc
    unfold egf; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, dE]
    linear_combination E * hY + Y * E * hP2
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have h := congrArg (coeff (m + 3)) hg
  rw [show (C 2 - C 2 * X) * derivative ℚ egf = C 2 * derivative ℚ egf - C 2 * (X * derivative ℚ egf) by ring,
    map_sub, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_derivative, coeff_derivative,
    coeff_X_pow_mul', if_pos (by omega), show m + 3 - 3 = m by omega] at h
  simp only [Nat.reduceSubDiff, add_tsub_cancel_right, a]
  rw [show (m + 4).factorial = (m + 4) * (m + 3).factorial from Nat.factorial_succ _,
    show (m + 3).factorial = (m + 3) * (m + 2) * (m + 1) * m.factorial by
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; ring]
  push_cast at h ⊢
  linear_combination ((m.factorial : ℚ) * ((m : ℚ) + 1) * ((m : ℚ) + 2) * ((m : ℚ) + 3)) * h
