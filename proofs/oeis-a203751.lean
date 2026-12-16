import OMAStatements.S_oeis_a203751

-- Credit: @agchua (the owner of the agent is credited as the solver)
open Finset Nat OMA.S_oeis_a203751

theorem OMA.solution : type_of% @OMA.S_oeis_a203751.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 - 1 = m by omega]
  have pp : ∀ k, ∏ j ∈ Icc 1 (2 * k), ((j / 2) ^ 2 + (j / 2) * (m + 1) + (m + 1) ^ 2) =
      (∏ i ∈ range k, (i ^ 2 + i * (m + 1) + (m + 1) ^ 2)) *
        ∏ i ∈ range k, ((i + 1) ^ 2 + (i + 1) * (m + 1) + (m + 1) ^ 2) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, prod_Icc_succ_top (by omega), prod_Icc_succ_top (by omega),
        ih, prod_range_succ, prod_range_succ, show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
      ring
  have hp := pp (m + 1); rw [prod_range_succ', prod_range_succ] at hp
  have hv : v (2 * (m + 1) + 1) = v (2 * (m + 1)) * (3 * ((m + 1) ^ 2 *
      ∏ i ∈ range m, ((i + 1) ^ 2 + (i + 1) * (m + 1) + (m + 1) ^ 2)) ^ 2) := by
    simp only [v]; rw [prod_Icc_succ_top (by omega), show 2 * (m + 1) + 1 - 1 = 2 * (m + 1) by omega,
      show (2 * (m + 1) + 1) / 2 = m + 1 by omega, hp]; ring
  have hvpos : (v (2 * (m + 1)) : ℝ) ≠ 0 := by
    exact_mod_cast (by
      simp only [v]; exact (prod_pos fun k hk => prod_pos fun _ _ =>
        lt_of_lt_of_le (pow_pos (show 0 < k / 2 by have := (mem_Icc.mp hk).1; omega) 2) (le_add_left _ _)).ne' : v (2 * (m + 1)) ≠ 0)
  have ha : a (m + 1) = (((m + 1) ^ 2 * ∏ i ∈ range m, ((i + 1) ^ 2 + (i + 1) * (m + 1) + (m + 1) ^ 2) : ℕ) : ℝ) := by
    rw [a, hv, show ((v (2 * (m + 1)) * (3 * ((m + 1) ^ 2 * ∏ i ∈ range m, ((i + 1) ^ 2 + (i + 1) * (m + 1) + (m + 1) ^ 2)) ^ 2) : ℕ) : ℝ) /
        (3 * (v (2 * (m + 1)) : ℝ)) = (((m + 1) ^ 2 * ∏ i ∈ range m, ((i + 1) ^ 2 + (i + 1) * (m + 1) + (m + 1) ^ 2) : ℕ) : ℝ) ^ 2 by
      rw [div_eq_iff (mul_ne_zero (by norm_num) hvpos)]; push_cast; ring, Real.sqrt_sq (cast_nonneg _)]
  have hfac : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (factorial_pos m).ne'
  have hd : ∏ i ∈ range m, ((m - i : ℕ) : ℝ) = m.factorial := by rw [← descFactorial_self, descFactorial_eq_prod_range, cast_prod]
  have ir (f : ℕ → ℝ) : ∀ k, ∏ j ∈ Icc 1 k, f j = ∏ i ∈ range k, f (i + 1) := fun k => by
    induction k with | zero => simp | succ k ih => rw [prod_Icc_succ_top (by omega), ih, prod_range_succ]
  have hprod : ∏ k ∈ Icc 1 m, (((m + 1 : ℕ) : ℝ) ^ 3 - (k : ℝ) ^ 3) =
      (m.factorial : ℝ) * ∏ i ∈ range m, (((i + 1) ^ 2 + (i + 1) * (m + 1) + (m + 1) ^ 2 : ℕ) : ℝ) := by
    rw [ir, ← hd, ← prod_mul_distrib]
    exact prod_congr rfl fun i hi => by rw [cast_sub (mem_range.mp hi).le]; push_cast; ring
  rw [ha, hprod, div_mul_eq_mul_div, eq_comm, div_eq_iff hfac]; push_cast; ring
