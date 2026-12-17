import OMAStatements.S_oeis_a126932

open OMA.S_oeis_a126932 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a126932.main := fun n hn => by
  have rs : root ^ 2 = (1 + X) * (1 - C 3 * X) := by
    have bh : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) ^ 2 = (1 : ℚ⟦X⟧) + X := by
      rw [pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num, binomialSeries_nat, pow_one]
    rw [root, mul_pow, ← map_pow, bh, map_add, map_one, rescale_X, map_neg]; ring
  have rd : (1 + X) * (1 - C 3 * X) * derivative ℚ root + (1 + C 3 * X) * root = 0 := by
    have h : 2 * root * derivative ℚ root = -2 * (1 + C 3 * X) := by
      calc _ = derivative ℚ (root ^ 2) := by rw [derivative_pow]; norm_num
        _ = _ := by rw [rs]; simp [Derivation.leibniz, smul_eq_mul]; simp only [map_ofNat]; ring
    refine (mul_eq_zero.mp (by linear_combination root * h - 2 * derivative ℚ root * rs : (2 : ℚ⟦X⟧) * _ = 0)).resolve_left
      fun e => by have hc := congrArg constantCoeff e; norm_num only [map_ofNat, map_zero] at hc
  have dr : C 2 * (C 2 - C 13 * X + C 21 * X ^ 2) * generatingFunction = root + C 3 * (1 - C 3 * X) := by
    rw [generatingFunction, mul_left_comm, PowerSeries.mul_inv_cancel _ (by norm_num), mul_one]
  have de : (C 2 - C 11 * X + C 8 * X ^ 2 + C 21 * X ^ 3) * derivative ℚ generatingFunction
      + (C 21 * X ^ 2 + C 28 * X - C 11) * generatingFunction + C 3 = 0 := by
    refine (mul_eq_zero.mp (?_ : (C 2 * (1 - C 3 * X) : ℚ⟦X⟧) * _ = 0)).resolve_left
      fun e => by have hc := congrArg constantCoeff e; norm_num at hc
    have h := congrArg (derivative ℚ) dr
    simp [Derivation.leibniz, smul_eq_mul, pow_two] at h
    have hd := dr; have hr := rd; simp only [map_ofNat] at h hd hr ⊢
    linear_combination (1 - 3 * X) * (1 + X) * h + (1 + 3 * X) * hd + hr
  have cs (f : ℚ⟦X⟧) (k : ℕ) : coeff k (X * f) = if 1 ≤ k then coeff (k - 1) f else 0 := by
    simpa only [pow_one] using coeff_X_pow_mul' f 1 k
  have h := congrArg (coeff (n - 1)) de
  simp only [add_mul, sub_mul, mul_assoc, map_add, map_sub, coeff_C_mul, cs, coeff_X_pow_mul',
    coeff_derivative, map_zero, coeff_C, show n - 1 ≠ 0 by omega, if_false] at h
  by_cases h3 : n = 3
  · subst n; norm_num [a, coeff_X_pow_mul', coeff_succ_X_mul, coeff_derivative] at h ⊢; linear_combination h
  · simp only [show 1 ≤ n - 1 by omega, show 2 ≤ n - 1 by omega, show 3 ≤ n - 1 by omega, if_true,
      show n - 1 + 1 = n by omega, show n - 2 + 1 = n - 1 by omega, show n - 3 + 1 = n - 2 by omega,
      show n - 4 + 1 = n - 3 by omega, show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega,
      show n - 1 - 3 = n - 4 by omega] at h
    push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
      Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub (show 4 ≤ n by omega)] at h
    unfold a; linear_combination h
