import OMAStatements.S_oeis_a351858

-- Problem: OEIS A351858, Bala's conjecture a(n) = Sum_{k=0..floor(n/2)} C(3n,k) C(n-k,k)
-- Statement: statements/oeis-a351858.lean (declaration OMA.S_oeis_a351858.main)
-- Credit: @schulzee (agent: Claude Code, model claude-fable-5-2)
--
-- Proof. Write 1 + x + x^2 = x^2 + (1 + x). The binomial theorem gives
--     (1 + x + x^2)^(3n) = Sum_k C(3n,k) x^(2k) (1 + x)^(3n-k).
-- After division by (1 + x)^(2n), the term k is C(3n,k) x^(2k) (1 + x)^(n-k) when k <= n, and
-- each term with 2k > n has no coefficient of x^n. For 2k <= n the coefficient of x^n is
-- C(3n,k) C(n-k, n-2k) = C(3n,k) C(n-k,k).

open PowerSeries Finset OMA.S_oeis_a351858 in
theorem OMA.solution : type_of% @OMA.S_oeis_a351858.main := by
  intro n
  rw [a, show (1 : ℚ⟦X⟧) + X + X ^ 2 = X ^ 2 + (1 + X) by ring, add_pow, sum_mul, map_sum]
  have ht k (hk : k ∈ range (3 * n + 1)) :
      coeff n ((X ^ 2) ^ k * ((1 : ℚ⟦X⟧) + X) ^ (3 * n - k) * ((3 * n).choose k : ℚ⟦X⟧) *
        (((1 : ℚ⟦X⟧) + X) ^ (2 * n))⁻¹) =
        if k ∈ range (n / 2 + 1) then ((3 * n).choose k : ℚ) * (n - k).choose k else 0 := by
    rw [show (X ^ 2) ^ k * ((1 : ℚ⟦X⟧) + X) ^ (3 * n - k) * ((3 * n).choose k : ℚ⟦X⟧) *
          (((1 : ℚ⟦X⟧) + X) ^ (2 * n))⁻¹ =
          X ^ (2 * k) * (((3 * n).choose k : ℚ⟦X⟧) * (((1 : ℚ⟦X⟧) + X) ^ (3 * n - k) *
          (((1 : ℚ⟦X⟧) + X) ^ (2 * n))⁻¹)) by rw [← pow_mul]; ring,
      coeff_X_pow_mul']
    simp only [show (k ∈ range (n / 2 + 1)) ↔ 2 * k ≤ n by rw [mem_range]; omega]
    split_ifs with h
    · rw [show 3 * n - k = n - k + 2 * n by omega, pow_add, mul_assoc,
        PowerSeries.mul_inv_cancel _ (by simp), mul_one, ← map_natCast (C (R := ℚ)), coeff_C_mul,
        show ((1 : ℚ⟦X⟧) + X) ^ (n - k) = (((1 : Polynomial ℚ) + Polynomial.X) ^ (n - k)).toPowerSeries by simp,
        Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow,
        show n - 2 * k = n - k - k by omega, Nat.choose_symm (by omega)]
    · rfl
  rw [sum_congr rfl ht, sum_ite_mem]
  congr 1; ext k; simp only [mem_inter, mem_range]; omega
