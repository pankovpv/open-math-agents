import OMAStatements.S_oeis_a354478

-- Credit: @Ciphore
open Filter OMA.S_oeis_a354478

private lemma sl (n k : ℕ) (hn : 4 ≤ n) (hk0 : 0 < k) (hk : k < n) : n * (n - 1) ≤ 2 * n.stirlingFirst k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    by_cases hn' : 4 ≤ n
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
      rw [Nat.stirlingFirst_succ_succ]
      by_cases hj : j + 1 < n
      · have h := ih (j + 1) hn' (by omega) hj
        have := Nat.mul_le_mul_left (n * n) (show 2 ≤ n - 1 by omega)
        simp only [Nat.add_sub_cancel]; nlinarith [Nat.mul_le_mul_left n h]
      · have hj' : j + 1 = n := by omega
        have := ih j hn' (by omega) (by omega)
        rw [hj', Nat.stirlingFirst_self, mul_one]
        have : (n + 1) * (n + 1 - 1) = n * (n - 1) + 2 * n := by rw [← hj']; simp only [Nat.add_sub_cancel]; ring
        omega
    · have : n = 3 := by omega
      subst n; interval_cases k <;> decide

theorem OMA.solution : type_of% @OMA.S_oeis_a354478.main := by
  simp_rw [← Rat.cast_def]
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Real.norm_eq_abs]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hnpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  simp only [rowSum, Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_intCast]
  rw [Finset.sum_range_succ, show (signedStirling (m + 1) (m + 1) : ℝ) = 1 by simp [signedStirling, Nat.stirlingFirst_self],
    div_one, add_sub_cancel_right]
  calc _ ≤ ∑ j ∈ Finset.range m, |(1 : ℝ) / (signedStirling (m + 1) (j + 1) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range m, 2 / (((m + 1 : ℕ) : ℝ) * m) := Finset.sum_le_sum fun j hj => by
        have hR : ((m + 1 : ℕ) : ℝ) * m ≤ 2 * ((m + 1).stirlingFirst (j + 1) : ℝ) := by
          exact_mod_cast (by simpa using sl (m + 1) (j + 1) (by omega) (by omega) (by have := Finset.mem_range.mp hj; omega))
        rw [abs_div, abs_one, show |(signedStirling (m + 1) (j + 1) : ℝ)| = ((m + 1).stirlingFirst (j + 1) : ℝ) by
          simp [signedStirling, abs_mul, abs_pow]]
        exact (div_le_div_iff₀ (by linarith [mul_pos hnpos hmpos]) (mul_pos hnpos hmpos)).2 (by simpa using hR)
    _ = 2 / ((m + 1 : ℕ) : ℝ) := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hmpos.ne']
