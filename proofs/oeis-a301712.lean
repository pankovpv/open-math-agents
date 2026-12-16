import OMAStatements.S_oeis_a301712
import Mathlib

open PowerSeries OMA.S_oeis_a301712

private def f (n : ℕ) : ℚ :=
  if n = 0 then 1 else (27 * (n : ℚ) - b n - 5 * A014017 ((n : ℤ) - 2)) / 5

theorem OMA.solution : type_of% @OMA.S_oeis_a301712.main := by
  have bP (k : ℕ) : b (k + 5) = b k := by unfold b; rw [Nat.add_mod_right]
  have aS (k : ℤ) : A014017 (k + 4) = -A014017 k := by unfold A014017; split_ifs <;> omega
  have mk_mul : PowerSeries.mk f * (X ^ 10 - X ^ 9 + X ^ 6 - 2 * X ^ 5 + X ^ 4 - X + 1 : ℚ⟦X⟧) =
      X ^ 10 + 4 * X ^ 9 + 5 * X ^ 8 + 6 * X ^ 7 + 7 * X ^ 6 + 8 * X ^ 5 + 7 * X ^ 4 +
      6 * X ^ 3 + 5 * X ^ 2 + 4 * X + 1 := by
    ext n
    rcases Nat.lt_or_ge n 11 with hn | hn
    · interval_cases n <;>
        simp [mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C, ← map_ofNat C, coeff_X, f, b, A014017] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
      rw [show PowerSeries.mk f * (X ^ 10 - X ^ 9 + X ^ 6 - 2 * X ^ 5 + X ^ 4 - X + 1 : ℚ⟦X⟧) =
        PowerSeries.mk f * X ^ 10 - PowerSeries.mk f * X ^ 9 + PowerSeries.mk f * X ^ 6 - PowerSeries.mk f * C 2 * X ^ 5 +
        PowerSeries.mk f * X ^ 4 - PowerSeries.mk f * X ^ 1 + PowerSeries.mk f by simp only [map_ofNat]; ring,
        show (X ^ 10 + 4 * X ^ 9 + 5 * X ^ 8 + 6 * X ^ 7 + 7 * X ^ 6 + 8 * X ^ 5 + 7 * X ^ 4 + 6 * X ^ 3 + 5 * X ^ 2 + 4 * X + 1 : ℚ⟦X⟧) =
        X ^ 10 + C 4 * X ^ 9 + C 5 * X ^ 8 + C 6 * X ^ 7 + C 7 * X ^ 6 + C 8 * X ^ 5 + C 7 * X ^ 4 + C 6 * X ^ 3 + C 5 * X ^ 2 + C 4 * X ^ 1 + 1 by simp only [map_ofNat]; ring]
      simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mul_C, coeff_C_mul, coeff_X_pow, coeff_C, coeff_one, coeff_mk]
      simp (disch := omega) only [show ∀ j ≤ 11, j ≤ m + 11 from fun _ _ => by omega,
        show ∀ j ≤ 10, m + 11 ≠ j from fun _ _ => by omega, if_true, if_false,
        show ∀ j ≤ 11, m + 11 - j = m + (11 - j) from fun _ _ => by omega, Nat.reduceSub, mul_zero, add_zero]
      simp (disch := omega) only [f, show ∀ j ≥ 1, m + j ≠ 0 from fun _ _ => by omega, if_false]
      set M : ℤ := (m : ℤ) - 1
      have ea (k : ℕ) (hk : 1 ≤ k) : ((m + k : ℕ) : ℤ) - 2 = M + (k - 1 : ℕ) := by omega
      simp (disch := omega) only [ea, Nat.reduceSub]
      rw [show M + (10 : ℕ) = (M + (6 : ℕ)) + 4 by omega, aS,
        show M + (9 : ℕ) = (M + (5 : ℕ)) + 4 by omega, aS,
        show M + (6 : ℕ) = (M + (2 : ℕ)) + 4 by omega, aS,
        show M + (5 : ℕ) = (M + (1 : ℕ)) + 4 by omega, aS,
        show M + (4 : ℕ) = M + 4 by omega, aS]
      rw [show b (m + 11) = b (m + 1) by rw [show m + 11 = m + 6 + 5 by omega, bP, show m + 6 = m + 1 + 5 by omega, bP],
        show b (m + 6) = b (m + 1) by rw [show m + 6 = m + 1 + 5 by omega, bP],
        show b (m + 10) = b (m + 5) by rw [show m + 10 = m + 5 + 5 by omega, bP],
        show b (m + 7) = b (m + 2) by rw [show m + 7 = m + 2 + 5 by omega, bP]]
      push_cast; ring
  intro n hn
  have hD : constantCoeff (X ^ 10 - X ^ 9 + X ^ 6 - 2 * X ^ 5 + X ^ 4 - X + 1 : ℚ⟦X⟧) ≠ 0 := by simp
  have key : (X ^ 10 + 4 * X ^ 9 + 5 * X ^ 8 + 6 * X ^ 7 + 7 * X ^ 6 + 8 * X ^ 5 + 7 * X ^ 4 +
      6 * X ^ 3 + 5 * X ^ 2 + 4 * X + 1 : ℚ⟦X⟧) *
      (X ^ 10 - X ^ 9 + X ^ 6 - 2 * X ^ 5 + X ^ 4 - X + 1)⁻¹ = PowerSeries.mk f := by
    rw [← mk_mul, mul_assoc, PowerSeries.mul_inv_cancel _ hD, mul_one]
  unfold a; rw [key, coeff_mk, f, if_neg (by omega)]; ring
