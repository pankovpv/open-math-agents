import OMAStatements.S_oeis_a025191
import Mathlib

open OMA.S_oeis_a025191 Polynomial Finset

private noncomputable abbrev P : ℚ[X] := 1 + X + X ^ 2

private theorem degPn (n : ℕ) : (P ^ n).natDegree ≤ 2 * n := by
  have hP : P.natDegree ≤ 2 := by unfold P; compute_degree
  exact natDegree_pow_le.trans (by nlinarith)

private theorem reflPn (n : ℕ) : reflect (2 * n) (P ^ n) = P ^ n := by
  have hP : reflect 2 P = P := by
    ext i; rw [coeff_reflect]
    by_cases hi : i ≤ 2
    · rw [revAt_le hi]; interval_cases i <;> simp [P, coeff_X, coeff_one]
    · rw [revAt_eq_self_of_lt (by omega)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', show 2 * (n + 1) = 2 + 2 * n by ring,
      reflect_mul _ _ (by unfold P; compute_degree) (degPn n), hP, ih]

theorem OMA.solution : type_of% @OMA.S_oeis_a025191.main := by
  have two_A (n : ℕ) : 2 * A027914 n = 3 ^ n + t n n := by
    have tot : ∑ k ∈ range (2 * n + 1), t n k = 3 ^ n := by
      have h := eval_eq_sum_range' (p := P ^ n) (n := 2 * n + 1) (by have := degPn n; omega) 1
      simp only [one_pow, mul_one, eval_pow, P, eval_add, eval_one, eval_X] at h
      norm_num at h; simpa [t] using h.symm
    rw [show 2 * n + 1 = (n + 1) + n by ring, sum_range_add] at tot
    have h2 : ∑ x ∈ range n, t n (n + 1 + x) = ∑ x ∈ range n, t n x := by
      rw [← sum_range_reflect (fun x => t n x) n]
      refine sum_congr rfl fun x hx => ?_
      rw [mem_range] at hx
      unfold t; conv_lhs => rw [← reflPn n]
      rw [coeff_reflect, revAt_le (by omega : n + 1 + x ≤ 2 * n)]
      congr 1; omega
    have h3 : A027914 n = ∑ x ∈ range n, t n x + t n n := sum_range_succ ..
    rw [h2] at tot; unfold A027914 at h3 ⊢; linear_combination tot + h3
  have cent (n : ℕ) : t n n = ∑ j ∈ range (n + 1), (n.choose j : ℚ) * if 2 ∣ j then (j.choose (j / 2) : ℚ) else 0 := by
    unfold t; rw [show (1 + X + X ^ 2 : ℚ[X]) = X + (1 + X ^ 2) by ring, add_pow, finsetSum_coeff, ← sum_range_reflect _ (n + 1)]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have hsq : ((1 + X ^ 2 : ℚ[X]) ^ j).coeff j = if 2 ∣ j then (j.choose (j / 2) : ℚ) else 0 := by
      rw [show (1 + X ^ 2 : ℚ[X]) ^ j = expand ℚ 2 ((1 + X) ^ j) by simp [expand_X], coeff_expand two_pos, coeff_one_add_X_pow]
    rw [show n + 1 - 1 - j = n - j by omega, mul_comm, ← C_eq_natCast, coeff_C_mul, coeff_X_pow_mul',
      if_pos (by omega), show n - (n - j) = j by omega, hsq, Nat.choose_symm (by omega)]
  have egfc (n : ℕ) : A081673 n = 3 ^ n - 1 + t n n := by
    set B : PowerSeries ℚ := PowerSeries.mk fun k => if Even k then 1 / ((k / 2).factorial : ℚ) ^ 2 else 0 with hB
    have e1 : egf = PowerSeries.mk (fun k => (3 : ℚ) ^ k / k.factorial) - PowerSeries.exp ℚ + B * PowerSeries.exp ℚ := by unfold egf; ring
    rw [cent]; unfold A081673
    rw [e1, map_add, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_exp, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [hB, PowerSeries.coeff_mk, PowerSeries.coeff_exp, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    have hf : (n.factorial : ℚ) ≠ 0 := by positivity
    rw [mul_add, mul_sub, mul_div_cancel₀ _ hf, mul_one_div_cancel hf, mul_sum]
    congr 1; refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    by_cases he : 2 ∣ j
    · obtain ⟨h, rfl⟩ := he
      rw [if_pos (even_two_mul h), if_pos (dvd_mul_right 2 h), Nat.mul_div_cancel_left _ two_pos,
        Nat.cast_choose ℚ (by omega : 2 * h ≤ n), Nat.cast_choose ℚ (by omega : h ≤ 2 * h), show 2 * h - h = h by omega]
      field_simp
    · rw [if_neg he, if_neg (by rwa [even_iff_two_dvd])]; simp
  have p1 (m : ℕ) : a (m + 1) = A027914 (m + 1) - A027914 m := by
    unfold a A027914 T
    rw [Finset.sum_sub_distrib, Finset.sum_range_succ' (f := fun k => if 1 ≤ m + 1 ∧ 1 ≤ k then t (m + 1 - 1) (k - 1) else 0)]; simp
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]; refine ⟨p1 m, ?_⟩
  rw [p1, egfc, egfc]; linear_combination two_A (m + 1) / 2 - two_A m / 2
