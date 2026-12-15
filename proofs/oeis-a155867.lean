import OMAStatements.S_oeis_a155867
import Mathlib

open OMA.S_oeis_a155867 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a155867.main := by
  have nC (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : PowerSeries ℚ) = C (OfNat.ofNat n : ℚ) := (map_ofNat C n).symm
  have cXd (F : PowerSeries ℚ) k : coeff k (X * d⁄dX ℚ F) = coeff k F * k := by
    cases k with
    | zero => simp
    | succ k => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
  refine ⟨?_, fun S0 A h n hn => ?_⟩
  · let u : PowerSeries ℚ := (1 - (1 - 10 * X + 19 * X ^ 2 - 10 * X ^ 3 + X ^ 4)) * C (1 / 4)
    have hu : constantCoeff u = 0 := by simp [u]
    have ha := HasSubst.of_constantCoeff_zero' hu
    have hcat : (map (Nat.castRingHom ℚ) catalanSeries) ^ 2 * X + 1 = map (Nat.castRingHom ℚ) catalanSeries := by
      simpa using congrArg (map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
    have hc := congrArg (substAlgHom ha) hcat
    rw [map_add, map_mul, map_pow, map_one, substAlgHom_X] at hc
    let S := 1 - 2 * u * substAlgHom ha (map (Nat.castRingHom ℚ) catalanSeries)
    have hS0 : constantCoeff S = 1 := by simp [S, hu]
    obtain ⟨B, hB⟩ : X ∣ (1 - 3 * X + X ^ 2 - S) := by simp [X_dvd_iff, hS0]
    have hinv := PowerSeries.mul_inv_cancel (2 * (1 - X) : PowerSeries ℚ) (by simp [nC])
    have h4 : (4 : PowerSeries ℚ) * C (1 / 4) = 1 := by rw [nC, ← map_mul]; norm_num
    refine ⟨S, B * (2 * (1 - X))⁻¹, ?_, hS0, ?_⟩
    · linear_combination (4 * u) * hc - (1 - (1 - 10 * X + 19 * X ^ 2 - 10 * X ^ 3 + X ^ 4)) * h4
    · linear_combination (X * B) * hinv - hB
  · obtain ⟨hS0, _, hA0⟩ := h
    let Q : PowerSeries ℚ := X * (1 - X)
    let L : PowerSeries ℚ := -1 + 3 * X - X ^ 2
    let D : PowerSeries ℚ := L ^ 2 - 4 * Q * (1 - X)
    let D' : PowerSeries ℚ := -10 + 38 * X - 30 * X ^ 2 + 4 * X ^ 3
    let P : PowerSeries ℚ := X - 11 * X ^ 2 + 29 * X ^ 3 - 29 * X ^ 4 + 11 * X ^ 5 - X ^ 6
    have hquad : Q * A ^ 2 + L * A + (1 - X) = 0 := (mul_eq_zero.mp (show (4 * Q) * (Q * A ^ 2 + L * A + (1 - X)) = 0 by
      linear_combination hS0 + (2 * Q * A - (1 - 3 * X + X ^ 2) - S0) * hA0)).resolve_left (by
        simp [Q, X_ne_zero, sub_eq_zero]; and_intros <;> intro h <;> simpa [nC] using congrArg constantCoeff h)
    set S : PowerSeries ℚ := 2 * Q * A + L with hSdef
    have hS : S ^ 2 = D := by rw [hSdef]; linear_combination (4 * Q) * hquad
    have hA : 2 * Q * A = -L + S := by rw [hSdef]; ring
    have hdD : d⁄dX ℚ D = D' := by simp [D, D', Q, L, nC, Derivation.leibniz] <;> simp only [map_ofNat] <;> push_cast <;> ring
    have hda : d⁄dX ℚ (2 * Q) = 2 - 4 * X := by simp [Q, nC, Derivation.leibniz] <;> simp only [map_ofNat] <;> push_cast <;> ring
    have hdb : d⁄dX ℚ L = 3 - 2 * X := by simp [L, nC, Derivation.leibniz] <;> simp only [map_ofNat] <;> push_cast <;> ring
    have h1 : 2 * S * d⁄dX ℚ S = D' := by
      have := congrArg (d⁄dX ℚ) hS; rw [derivative_pow, hdD] at this; rw [← this]; push_cast; ring
    have E1 : (2 - 4 * X) * A + 2 * Q * d⁄dX ℚ A = -(3 - 2 * X) + d⁄dX ℚ S := by
      have := congrArg (d⁄dX ℚ) hA
      rw [Derivation.leibniz, map_add, map_neg, hda, hdb, smul_eq_mul, smul_eq_mul] at this
      linear_combination this
    have E2 : 2 * D * d⁄dX ℚ S = D' * S := by linear_combination (-2 * d⁄dX ℚ S) * hS + S * h1
    have hode : P * d⁄dX ℚ A + (1 - 7 * X + 15 * X ^ 2 - 14 * X ^ 3 + 4 * X ^ 4) * A = 1 - X + X ^ 3 - X ^ 4 :=
      sub_eq_zero.mp <| (mul_eq_zero.mp (show (4 * D * Q) * _ = 0 by
        linear_combination (2 * D * P) * E1 + P * E2 - (P * D') * hA)).resolve_left (by
          simp [D, Q, L, X_ne_zero, sub_eq_zero]; and_intros <;> intro h <;> simpa [nC] using congrArg constantCoeff h)
    have e := congrArg (coeff n) hode
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    simp only [P, Nat.reduceSubDiff, nC, sub_mul, add_mul, neg_mul, pow_succ, pow_zero, one_mul, mul_assoc,
      map_add, map_sub, map_neg, coeff_C_mul, cXd, coeff_succ_X_mul, coeff_derivative, coeff_X, coeff_one] at e
    simp at e; push_cast at e ⊢; linarith
