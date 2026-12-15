import OMAStatements.S_oeis_a109263
import Mathlib

open OMA.S_oeis_a109263 PowerSeries

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a109263.main := by
  have nC (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : PowerSeries ℚ) = C (OfNat.ofNat n : ℚ) := (map_ofNat C n).symm
  have hcat : c ^ 2 * X + 1 = c := by simpa [c] using congrArg (map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  have ha := HasSubst.of_constantCoeff_zero' (show constantCoeff (X * c) = 0 by simp)
  have hG : G * (1 - X - X ^ 2) = X ^ 2 := by rw [G, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one]
  have h1 := congrArg (substAlgHom ha) hG
  rw [map_mul, map_sub, map_sub, map_pow, map_one, substAlgHom_X, coe_substAlgHom] at h1
  have hA : A * (1 - X * c - (X * c) ^ 2) = (X * c) ^ 2 := h1
  set S : PowerSeries ℚ := 1 - 2 * X * c
  have hS : S ^ 2 = 1 - 4 * X := by linear_combination 4 * X * hcat
  have hRT : (2 * X + 2 * S) * A = 1 - 2 * X - S := by linear_combination 2 * hA + 2 * X * (A + 1) * hcat
  have L0 : (-4 + 16 * X + 4 * X ^ 2) * A = (2 - 6 * X - 4 * X ^ 2) + (-2 + 2 * X) * S := by
    linear_combination (2 * X - 2 * S) * hRT + (4 * A + 2) * hS
  have hS1 : 2 * (1 - 4 * X) * d⁄dX ℚ S = d⁄dX ℚ (1 - 4 * X) * S := by
    have h1 := congrArg (d⁄dX ℚ) hS; simp only [pow_two, Derivation.leibniz, smul_eq_mul] at h1
    linear_combination (-2 * d⁄dX ℚ S) * hS + S * h1
  have th {P B U V : PowerSeries ℚ} (h : P * B = U + V * S) :
      d⁄dX ℚ P * B + P * d⁄dX ℚ B = d⁄dX ℚ U + d⁄dX ℚ V * S + V * d⁄dX ℚ S := by
    have h1 := congrArg (d⁄dX ℚ) h; simp only [Derivation.leibniz, map_add, smul_eq_mul] at h1; linear_combination h1
  have E1 := th L0
  simp only [nC, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, derivative_C, smul_eq_mul, nsmul_eq_mul,
    map_add, map_sub, map_neg, Derivation.map_one_eq_zero, mul_one, mul_zero, add_zero] at E1 hS1
  simp only [map_ofNat] at E1 hS1
  have h2ne : (2 : PowerSeries ℚ) ≠ 0 := by simp [nC]
  have L1 : (2 - 24 * X + 92 * X ^ 2 - 96 * X ^ 3 - 62 * X ^ 4 - 8 * X ^ 5) * (X * d⁄dX ℚ A) =
      (-X + 6 * X ^ 2 - 13 * X ^ 3 + 20 * X ^ 4) + (X - 15 * X ^ 3 + 2 * X ^ 4) * S :=
    mul_left_cancel₀ h2ne <| by
      linear_combination (-X + 8 * X ^ 2 - 15 * X ^ 3 - 4 * X ^ 4) * E1 +
        (-4 * X + 14 * X ^ 2 + 8 * X ^ 3) * L0 + (X - 5 * X ^ 2 + 3 * X ^ 3 + X ^ 4) * hS1
  have E2 := th L1
  simp only [nC, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, derivative_C, smul_eq_mul, nsmul_eq_mul,
    map_add, map_sub, map_neg, mul_one, mul_zero, add_zero] at E2
  simp only [map_ofNat] at E2
  have L2 : (2 - 40 * X + 314 * X ^ 2 - 1184 * X ^ 3 + 1990 * X ^ 4 - 584 * X ^ 5 - 1250 * X ^ 6 - 368 * X ^ 7 - 32 * X ^ 8) *
      (X * d⁄dX ℚ (X * d⁄dX ℚ A)) =
      (-X + 8 * X ^ 2 - 34 * X ^ 3 + 168 * X ^ 4 - 485 * X ^ 5 + 424 * X ^ 6 - 80 * X ^ 7) +
      (X + 2 * X ^ 2 - 66 * X ^ 3 + 204 * X ^ 4 - 179 * X ^ 5 + 138 * X ^ 6 - 4 * X ^ 7) * S := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one]
    exact mul_left_cancel₀ h2ne <| by
      linear_combination (2 * X - 16 * X ^ 2 + 30 * X ^ 3 + 8 * X ^ 4) * E2 +
        (24 * X - 88 * X ^ 2 - 40 * X ^ 3) * L1 + (X ^ 2 - 4 * X ^ 3 - 16 * X ^ 4 + 62 * X ^ 5 + 7 * X ^ 6 - 2 * X ^ 7) * hS1
  let R : PowerSeries ℚ := -4 + 80 * X - 628 * X ^ 2 + 2368 * X ^ 3 - 3980 * X ^ 4 + 1168 * X ^ 5 + 2500 * X ^ 6 + 736 * X ^ 7 + 64 * X ^ 8
  have hode : (2 * X + 2 * X ^ 2 + 2 * X ^ 3) * A + (-3 + 14 * X - 9 * X ^ 2 + 6 * X ^ 3) * (X * d⁄dX ℚ A) +
      (1 - 8 * X + 15 * X ^ 2 + 4 * X ^ 3) * (X * d⁄dX ℚ (X * d⁄dX ℚ A)) = -2 * X ^ 2 - 2 * X ^ 3 :=
    sub_eq_zero.mp <| (mul_eq_zero.mp (show R * _ = 0 by
      dsimp [R]
      linear_combination (2 * X - 30 * X ^ 2 + 158 * X ^ 3 - 308 * X ^ 4 + 46 * X ^ 5 + 98 * X ^ 6 + 594 * X ^ 7 + 272 * X ^ 8 + 32 * X ^ 9) * L0 +
        (6 - 76 * X + 332 * X ^ 2 - 552 * X ^ 3 + 254 * X ^ 4 - 108 * X ^ 5 - 48 * X ^ 6) * L1 +
        (-2 + 16 * X - 30 * X ^ 2 - 8 * X ^ 3) * L2)).resolve_left fun h => by simpa [R, nC] using congrArg (coeff 0) h
  intro n hn
  have e := congrArg (coeff n) hode
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  simp only [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega, show k + 4 - 3 = k + 1 by omega]
  simp only [nC, sub_mul, add_mul, neg_mul, pow_succ, pow_zero, one_mul, mul_assoc, map_add, map_sub, map_neg,
    coeff_C_mul, coeff_succ_X_mul, coeff_derivative, coeff_X] at e
  simp at e; push_cast at e ⊢; linear_combination e
