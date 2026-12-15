import OMAStatements.S_oeis_a077568

-- Credit: @agchua.

open OMA.S_oeis_a077568

theorem OMA.solution : type_of% @OMA.S_oeis_a077568.main := by
  have hP k : (ascPochhammer ℚ k).eval (3 / 2 : ℚ) * (2 * (k : ℚ) + 3) = 3 * (ascPochhammer ℚ k).eval (5 / 2 : ℚ) := by
    induction k with
    | zero => simp
    | succ k ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]; push_cast; linear_combination (5 / 2 + (k : ℚ)) * ih
  have hN (n k : ℕ) : (ascPochhammer ℚ k).eval (-(n : ℚ)) = (-1) ^ k * ((k.factorial : ℚ) * n.choose k) := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ih, Nat.descFactorial_succ]
      rcases Nat.lt_or_ge n k with h | h
      · rw [Nat.descFactorial_eq_zero_iff_lt.2 h]; simp
      · push_cast [Nat.cast_sub h]; ring
  let S (n : ℕ) : ℚ := ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * ((-2 : ℚ) ^ k / (2 * (k : ℚ) + 3))
  have haS n : a n = (Nat.doubleFactorial (2 * n + 3) : ℚ) * S n := by
    rw [a, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hT : term n k = 3 * ((n.choose k : ℚ) * ((-2 : ℚ) ^ k / (2 * (k : ℚ) + 3))) := by
      have hinv : (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 3)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      rw [term, hN n k, div_eq_iff (by positivity : (k.factorial : ℚ) ≠ 0), div_mul_eq_mul_div,
        div_eq_iff (ascPochhammer_pos k (5 / 2 : ℚ) (by norm_num)).ne']
      linear_combination ((n.choose k : ℚ) * (-2 : ℚ) ^ k * (2 * (k : ℚ) + 3)⁻¹ * k.factorial) * hP k -
        ((n.choose k : ℚ) * (-2 : ℚ) ^ k * k.factorial * (ascPochhammer ℚ k).eval (3 / 2 : ℚ)) * hinv -
        ((n.choose k : ℚ) * k.factorial * (ascPochhammer ℚ k).eval (3 / 2 : ℚ)) * neg_pow (2 : ℚ) k
    rw [hT]; ring
  have hSrec (n : ℕ) : (2 * (n : ℚ) + 5) * S (n + 1) = 2 * ((n : ℚ) + 1) * S n + (-1) ^ (n + 1) := by
    have hbin : ∑ k ∈ Finset.range (n + 1 + 1), ((n + 1).choose k : ℚ) * (-2 : ℚ) ^ k = (-1) ^ (n + 1) := by
      have h := add_pow (-2 : ℚ) 1 (n + 1); rw [show (-2 : ℚ) + 1 = -1 by norm_num] at h; rw [h]
      exact Finset.sum_congr rfl fun k _ => by rw [one_pow, mul_one]; ring
    have hext : S n = ∑ k ∈ Finset.range (n + 1 + 1), (n.choose k : ℚ) * ((-2 : ℚ) ^ k / (2 * (k : ℚ) + 3)) := by
      dsimp only [S]; rw [Finset.sum_range_succ _ (n + 1), Nat.choose_eq_zero_of_lt (by omega : n < n + 1)]; simp
    rw [hext]; dsimp only [S]
    rw [Finset.mul_sum, Finset.mul_sum, ← hbin, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have q := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq n k)
    push_cast [Nat.cast_sub hk'] at q
    linear_combination (((n + 1).choose k : ℚ) * (-2 : ℚ) ^ k) * mul_inv_cancel₀ (by positivity : (2 * (k : ℚ) + 3) ≠ 0) -
      (2 * (-2 : ℚ) ^ k * (2 * (k : ℚ) + 3)⁻¹) * q
  have hdf m : Nat.doubleFactorial (2 * (m + 1) + 3) = (2 * m + 3 + 2) * Nat.doubleFactorial (2 * m + 3) := by
    rw [show 2 * (m + 1) + 3 = 2 * m + 3 + 2 by ring]; exact Nat.doubleFactorial_add_two (2 * m + 3)
  have hrec m : a (m + 1) = 2 * ((m : ℚ) + 1) * a m + (-1) ^ (m + 1) * Nat.doubleFactorial (2 * m + 3) := by
    rw [haS (m + 1), haS m, hdf m]; push_cast; linear_combination (Nat.doubleFactorial (2 * m + 3) : ℚ) * hSrec m
  intro n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  have r1 := hrec (m + 1); have r0 := hrec m
  rw [show m + 1 + 1 = m + 2 by omega, hdf m] at r1
  push_cast at r1 ⊢; linear_combination r1 + (2 * (m : ℚ) + 5) * r0
