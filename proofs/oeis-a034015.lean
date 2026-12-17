import OMAStatements.S_oeis_a034015
open OMA.S_oeis_a034015 Polynomial Finset

private noncomputable abbrev Q : ℚ[X] := (X + 1) ^ 2 * ((X + 1) + 1)

private lemma inn (i n : ℕ) : ∑ j ∈ range (i + 1), (i.choose j : ℚ) * ((2 * i + j).choose n : ℚ) = (Q ^ i).coeff n := by
  rw [Q, mul_pow, add_pow (X + 1 : ℚ[X]) 1 i, mul_sum, finsetSum_coeff]
  refine sum_congr rfl fun j _ => ?_
  rw [one_pow, mul_one, ← mul_assoc, ← pow_mul, ← pow_add, coeff_mul_natCast, coeff_X_add_one_pow]; ring

private lemma out (n : ℕ) : ∑ i ∈ range (n + 1), (Q ^ i).coeff n * (-2 : ℚ) ^ (n - i) * ((n + 1).choose i : ℚ) =
    (Q ^ (n + 1)).coeff n / 2 := by
  have h0 : ((Q + C (-2)) ^ (n + 1)).coeff n = 0 := by
    rw [show Q + C (-2) = X * (X ^ 2 + 4 * X + 5) by simp only [Q, map_neg, C_ofNat]; ring, mul_pow, coeff_X_pow_mul']
    simp
  rw [add_pow, finsetSum_coeff, sum_range_succ] at h0
  simp only [← C_pow, coeff_mul_natCast, coeff_mul_C, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one] at h0
  have h1 : ∑ i ∈ range (n + 1), (Q ^ i).coeff n * (-2 : ℚ) ^ (n + 1 - i) * ((n + 1).choose i : ℚ) =
      -2 * ∑ i ∈ range (n + 1), (Q ^ i).coeff n * (-2 : ℚ) ^ (n - i) * ((n + 1).choose i : ℚ) := by
    rw [mul_sum]; refine sum_congr rfl fun i hi => ?_
    rw [show n + 1 - i = n - i + 1 by have := mem_range.mp hi; omega, pow_succ]; ring
  linarith

private lemma top (n : ℕ) : (Q ^ (n + 1)).coeff n =
    ∑ k ∈ range (n + 1), ((2 * n + 2).choose k : ℚ) * (2 ^ (k + 1) * ((n + 1).choose (k + 1) : ℚ)) := by
  rw [show Q ^ (n + 1) = (X + 1) ^ (2 * n + 2) * (X + C 2) ^ (n + 1) by
        rw [Q, mul_pow, ← pow_mul, add_assoc, show (1 : ℚ[X]) + 1 = C 2 by rw [← C_1, ← C_add]; norm_num]; ring_nf,
      coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun k hk => ?_
  have := mem_range.mp hk
  rw [coeff_X_add_one_pow, coeff_X_add_C_pow, show n + 1 - (n - k) = k + 1 by omega,
    Nat.choose_symm_of_eq_add (show n + 1 = (n - k) + (k + 1) by omega)]

theorem OMA.solution : type_of% @OMA.S_oeis_a034015.main := fun n => by
  have hR : ∑ i ∈ range (n + 1), ∑ j ∈ range (i + 1), (-2 : ℚ) ^ (n - i) * (i.choose j : ℚ) *
      ((2 * i + j).choose n : ℚ) * ((n + 1).choose i : ℚ) / (n + 1) =
      (∑ i ∈ range (n + 1), (Q ^ i).coeff n * (-2 : ℚ) ^ (n - i) * ((n + 1).choose i : ℚ)) / (n + 1) := by
    rw [sum_div]; refine sum_congr rfl fun i _ => ?_
    rw [← inn, sum_mul, sum_mul, sum_div]; refine sum_congr rfl fun _ _ => by ring
  rw [hR, out, top, a, div_div, sum_div]
  refine sum_congr rfl fun k _ => ?_
  have h' : ((n : ℚ) + 1) * (n.choose k : ℚ) = ((n + 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (2 : ℚ) ^ (k + 1) * ((2 * n + 2).choose k : ℚ) * h'
