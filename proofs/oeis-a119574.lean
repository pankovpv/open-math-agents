import OMAStatements.S_oeis_a119574
import Mathlib

-- Problem: A119574 (statement PR #18530 by @connoranderson). Credit: @ivillar.
open PowerSeries OMA.S_oeis_a119574

private noncomputable def K : ℚ⟦X⟧ := PowerSeries.map (Nat.castRingHom ℚ) catalanSeries

private lemma ct (f : ℚ⟦X⟧) (n : ℕ) : coeff n (X * d⁄dX ℚ f) = n * coeff n f := by
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a119574.main := by
  have hK : K ^ 2 * X + 1 = K := by
    simpa [K, map_add, map_mul, map_pow] using
      congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  refine ⟨1 - 2 * X * K, by simp, by linear_combination (4 * X) * hK, ?_⟩
  let u := X * d⁄dX ℚ K; let v := X * d⁄dX ℚ u
  have hG : PowerSeries.mk a = v + 4 * u + 4 * K := by
    ext n
    have h4 (f : ℚ⟦X⟧) : coeff n (4 * f) = 4 * coeff n f := by rw [← map_ofNat C 4, coeff_C_mul]
    rw [coeff_mk, map_add, map_add, h4, h4]; simp only [v, u, ct, K, coeff_map, catalanSeries_coeff, a, eq_natCast]
    have h := succ_mul_catalan_eq_centralBinom n; rw [Nat.centralBinom_eq_two_mul_choose] at h
    have h' : (((2 * n).choose n : ℕ) : ℚ) = ((n : ℚ) + 1) * (catalan n : ℚ) := by rw [← h]; push_cast; ring
    rw [h']; field_simp; ring
  have hu : u * (1 - 2 * X * K) = X * K ^ 2 := by
    have h := congrArg (d⁄dX ℚ) hK
    simp only [sq, map_add, Derivation.leibniz, derivative_X, smul_eq_mul, derivative_one] at h
    dsimp [u]; linear_combination -X * h
  have hv : v * (1 - 2 * X * K) = X * K ^ 2 + 4 * X * K * u + 2 * X * u ^ 2 := by
    have h := congrArg (d⁄dX ℚ) hu
    have d2 : d⁄dX ℚ (2 : ℚ⟦X⟧) = 0 := by rw [← map_ofNat (C (R := ℚ)) 2, derivative_C]
    simp only [sq, map_sub, Derivation.leibniz, derivative_X, smul_eq_mul, derivative_one, d2] at h
    dsimp [v, u] at h ⊢; linear_combination X * h
  rw [hG]
  linear_combination (2 * X * (1 - 2 * X * K) ^ 2) * hv +
    (8 * X ^ 2 * K * (1 - 2 * X * K) + 4 * X ^ 2 * (u * (1 - 2 * X * K) + X * K ^ 2) +
      8 * X * (1 - 2 * X * K) ^ 2) * hu +
    (-14 * X + 36 * X ^ 2 + 36 * X ^ 2 * K - 36 * X ^ 3 * K ^ 2) * hK
