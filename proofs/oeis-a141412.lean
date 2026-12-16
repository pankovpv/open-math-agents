import OMAStatements.S_oeis_a141412
import Mathlib

open OMA.S_oeis_a141412 PowerSeries

private def L : PowerSeries ℚ := mk fun n => if n = 0 then 0 else (-1) ^ (n + 1) / n
private def g (j N : ℕ) : ℚ := (-1) ^ (N + j) * j.factorial * Nat.stirlingFirst N j / N.factorial

theorem OMA.solution : type_of% @OMA.S_oeis_a141412.main := by
  let Us : PowerSeries ℚ := mk u
  let F (k : ℕ) : PowerSeries ℚ := mk fun n => (P n).coeff k
  have XUs : X * Us = L := by
    ext (_ | n); · simp [L]
    · rw [coeff_succ_X_mul]; simp only [Us, L, coeff_mk, u]; rw [if_neg (by omega)]; push_cast; ring
  have XF (k : ℕ) : X * F k = L ^ (k + 1) := by
    induction k with
    | zero =>
      have h0 : F 0 = Us := by
        ext (_ | n)
        · simp [F, Us, P, u]
        · simp [F, Us, P]
      rw [h0, XUs, pow_one]
    | succ k ih =>
      have hs : F (k + 1) = X * (Us * F k) := by
        ext (_ | n)
        · simp [F, P, Polynomial.coeff_one]
        · rw [coeff_succ_X_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          simp only [F, Us, coeff_mk, P, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_mul,
            Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
          rw [if_neg (by omega), zero_add]
          exact Fin.sum_univ_eq_sum_range (fun i => u i * (P (n - i)).coeff k) (n + 1)
      rw [hs, pow_succ', ← ih, ← XUs]; ring
  have dL : (1 + X) * d⁄dX ℚ L = 1 := by
    have h : d⁄dX ℚ L = mk fun n => (-1 : ℚ) ^ n := by
      ext n; rw [coeff_derivative]; simp only [L, coeff_mk]; rw [if_neg (by omega)]; push_cast; field_simp; ring
    rw [h]; ext (_ | n)
    · simp
    · rw [add_mul, one_mul, map_add, coeff_succ_X_mul]; simp [pow_succ]
  have cL (N j : ℕ) : coeff N (L ^ j) = g j N := by
    induction N generalizing j with
    | zero =>
      rcases j with _ | j; · simp [g]
      · rw [coeff_zero_eq_constantCoeff_apply, map_pow, show constantCoeff L = 0 by simp [L, ← coeff_zero_eq_constantCoeff_apply]]; simp [g]
    | succ N ih =>
      rcases j with _ | j
      · rw [pow_zero, coeff_one, if_neg (by omega)]; simp [g, Nat.stirlingFirst]
      · have h1 : coeff N ((1 + X) * d⁄dX ℚ (L ^ (j + 1))) = (N + 1) * coeff (N + 1) (L ^ (j + 1)) + N * coeff N (L ^ (j + 1)) := by
          rw [add_mul, one_mul, map_add, coeff_derivative]
          rcases N with _ | N
          · simp
          · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
        have dLp : (1 + X) * d⁄dX ℚ (L ^ (j + 1)) = ((j + 1 : ℚ)) • L ^ j := by
          rw [Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, Algebra.smul_def]
          simp only [map_add, map_one, map_natCast]; push_cast; linear_combination (L ^ j * ((j : ℚ⟦X⟧) + 1)) * dL
        rw [dLp, coeff_smul, ih, ih, smul_eq_mul] at h1
        have h2 : ((N : ℚ) + 1) * g (j + 1) (N + 1) + N * g (j + 1) N = (j + 1) * g j N := by
          simp only [g]; rw [Nat.stirlingFirst_succ_succ, Nat.factorial_succ (n := N), Nat.factorial_succ (n := j)]
          push_cast
          have : (N.factorial : ℚ) ≠ 0 := by positivity
          field_simp; ring
        exact mul_left_cancel₀ (by positivity : ((N : ℚ) + 1) ≠ 0) (by linarith)
  intro n k _
  simp only [T, d]
  rw [show (P n).coeff k = coeff (n + 1) (L ^ (k + 1)) by rw [← XF, coeff_succ_X_mul]; simp [F],
    cL, g, mul_assoc, mul_div_assoc]
  rcases neg_one_pow_eq_or ℚ (n + 1 + (k + 1)) with h | h <;> rw [h] <;> simp [mul_comm]
