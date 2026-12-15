import OMAStatements.S_oeis_a267184
import Mathlib

open OMA.S_oeis_a267184 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a267184.main := by
  have step n (hn : 1 ≤ n) : a (n + 4) = a n + 1 := by
    rw [a, a, T, dif_neg (by omega), dif_neg (by omega), Nat.add_sub_cancel]
  have hrec n (hn : 5 < n) : (a n : ℤ) = a (n - 1) + a (n - 4) - a (n - 5) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have h1 := step (m + 2) (by omega); have h2 := step (m + 1) (by omega)
    simp only [show m + 6 - 1 = m + 5 by omega, show m + 6 - 4 = m + 2 by omega,
      show m + 6 - 5 = m + 1 by omega]
    rw [show m + 2 + 4 = m + 6 by omega] at h1; rw [show m + 1 + 4 = m + 5 by omega] at h2
    rw [h1, h2]; push_cast; ring
  have hv : a 0 = 1 ∧ a 1 = 4 ∧ a 2 = 2 ∧ a 3 = 5 ∧ a 4 = 0 ∧ a 5 = 5 := by simp [a, T]
  refine ⟨hrec, ?_, ?_⟩
  · set F : PowerSeries ℤ := mk (fun n => (a n : ℤ)) with hF
    rw [show F * ((1 - X) ^ 2 * (1 + X) * (1 + X ^ 2)) =
        F + (-1 : ℤ) • (F * X ^ 1) + (-1 : ℤ) • (F * X ^ 4) + (1 : ℤ) • (F * X ^ 5) by
        simp only [zsmul_eq_mul]; push_cast; ring,
      show (1 + 3 * X - 2 * X ^ 2 + 3 * X ^ 3 - 6 * X ^ 4 + 2 * X ^ 5 : PowerSeries ℤ) =
        (1 : ℤ) • X ^ 0 + (3 : ℤ) • X ^ 1 + (-2 : ℤ) • X ^ 2 + (3 : ℤ) • X ^ 3 +
          (-6 : ℤ) • X ^ 4 + (2 : ℤ) • X ^ 5 by simp only [zsmul_eq_mul]; push_cast; ring]
    ext n
    simp only [map_add, map_zsmul, coeff_mul_X_pow', hF, coeff_mk, coeff_X_pow, smul_eq_mul]
    by_cases h : 5 < n
    · have hr := hrec n h; simp (disch := omega) only [if_pos, if_neg]; linarith
    · interval_cases n <;> simp [hv]
  · have hc k q (hk : 0 < k) : a (4 * q + k) = a k + q := by
      induction q with
      | zero => simp
      | succ q ih => rw [show 4 * (q + 1) + k = 4 * q + k + 4 by ring, step _ (by omega), ih]; omega
    rw [show (8 - 5 * cos ℚ + (1 + X) * cosh - sin ℚ + (16 + X) * sinh : PowerSeries ℚ) =
        C (8 : ℚ) - C (5 : ℚ) * cos ℚ + cosh + X * cosh - sin ℚ + C (16 : ℚ) * sinh + X * sinh by
        simp only [map_ofNat]; ring,
      show (4 : PowerSeries ℚ) = C (4 : ℚ) by simp only [map_ofNat]]
    ext n
    rcases n with _ | m
    · simp [coeff_C, cos, sin, cosh, sinh, hv]; norm_num
    · simp only [map_add, map_sub, coeff_C_mul, coeff_C, coeff_succ_X_mul, coeff_mk, cos, sin, cosh,
        sinh, if_neg (Nat.succ_ne_zero m)]
      rw [Nat.factorial_succ]
      have hm : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
      obtain ⟨q, rfl | rfl | rfl | rfl⟩ :
          ∃ q, m = 4 * q ∨ m = 4 * q + 1 ∨ m = 4 * q + 2 ∨ m = 4 * q + 3 := ⟨m / 4, by omega⟩
      · simp only [Nat.even_iff, show (4 * q + 1) % 2 = 1 by omega, show (4 * q) % 2 = 0 by omega,
          show (4 * q + 1) / 2 = 2 * q by omega, One.one, Nat.one_ne_zero, ↓reduceIte, not_false_eq_true, not_true_eq_false]
        rw [hc 1 q (by omega), hv.2.1, pow_mul]; push_cast; norm_num; field_simp; ring
      · simp only [Nat.even_iff, show (4 * q + 1 + 1) % 2 = 0 by omega, show (4 * q + 1) % 2 = 1 by omega,
          show (4 * q + 1 + 1) / 2 = 2 * q + 1 by omega, show 4 * q + 1 + 1 = 4 * q + 2 by omega,
          Nat.one_ne_zero, ↓reduceIte, not_false_eq_true, not_true_eq_false]
        rw [hc 2 q (by omega), hv.2.2.1, pow_succ, pow_mul]; push_cast; norm_num; field_simp; ring
      · simp only [Nat.even_iff, show (4 * q + 2 + 1) % 2 = 1 by omega, show (4 * q + 2) % 2 = 0 by omega,
          show (4 * q + 2 + 1) / 2 = 2 * q + 1 by omega, show 4 * q + 2 + 1 = 4 * q + 3 by omega,
          Nat.one_ne_zero, ↓reduceIte, not_false_eq_true, not_true_eq_false]
        rw [hc 3 q (by omega), hv.2.2.2.1, pow_succ, pow_mul]; push_cast; norm_num; field_simp; ring
      · simp only [Nat.even_iff, show (4 * q + 3 + 1) % 2 = 0 by omega, show (4 * q + 3) % 2 = 1 by omega,
          show (4 * q + 3 + 1) / 2 = 2 * (q + 1) by omega, show 4 * q + 3 + 1 = 4 * q + 4 by omega,
          Nat.one_ne_zero, ↓reduceIte, not_false_eq_true, not_true_eq_false]
        rw [hc 4 q (by omega), hv.2.2.2.2.1, pow_mul]; push_cast; norm_num; field_simp; ring
