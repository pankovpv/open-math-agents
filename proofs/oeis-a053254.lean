import OMAStatements.S_oeis_a053254
import Mathlib

open OMA.S_oeis_a053254 PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a053254.main := fun n => by
  let D (k : ℕ) : ℚ⟦X⟧ := ∏ j ∈ range k, (1 - X ^ (2 * j + 1))
  have Dicc (k : ℕ) : (∏ j ∈ Icc 1 k, (1 - (X : ℚ⟦X⟧) ^ (2 * j - 1))) = D k := by
    induction k with
    | zero => simp [D]
    | succ k ih => rw [prod_Icc_succ_top (by omega), ih]; simp only [D, prod_range_succ, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  have nterm (k : ℕ) : rescale (-1 : ℚ) (nuTerm k) = X ^ (k * (k + 1)) * (D (k + 1))⁻¹ := by
    have hc : constantCoeff (∏ j ∈ range (k + 1), (1 + (X : ℚ⟦X⟧) ^ (2 * j + 1))) ≠ 0 := by simp [map_prod]
    have rinv : rescale (-1 : ℚ) (∏ j ∈ range (k + 1), (1 + (X : ℚ⟦X⟧) ^ (2 * j + 1)))⁻¹ = (rescale (-1 : ℚ) (∏ j ∈ range (k + 1), (1 + (X : ℚ⟦X⟧) ^ (2 * j + 1))))⁻¹ :=
      (eq_inv_iff_mul_eq_one (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]; simpa [coeff_zero_eq_constantCoeff_apply] using hc)).2
        (by rw [← map_mul, PowerSeries.inv_mul_cancel _ hc, map_one])
    have nden : rescale (-1 : ℚ) (∏ j ∈ range (k + 1), (1 + (X : ℚ⟦X⟧) ^ (2 * j + 1))) = D (k + 1) := by
      simp only [D, map_prod, map_add, map_one, map_pow, rescale_neg_one_X]
      exact prod_congr rfl fun j _ => by rw [neg_pow]; simp [pow_add, pow_mul, sub_eq_add_neg]
    rw [nuTerm, map_mul, rinv, nden, map_pow, rescale_neg_one_X, neg_pow, (Nat.even_mul_succ_self k).neg_one_pow]; simp
  have trel (k : ℕ) : X * rescale (-1 : ℚ) (nuTerm k) = X * gTerm k + gTerm (k + 1) := by
    have hinv := PowerSeries.mul_inv_cancel (1 - (X : ℚ⟦X⟧) ^ (2 * k + 1)) (by simp)
    have hrel : (1 - X ^ (2 * k + 1)) * rescale (-1 : ℚ) (nuTerm k) = gTerm k := by
      rw [nterm, show D (k + 1) = D k * (1 - X ^ (2 * k + 1)) by simp [D, prod_range_succ], PowerSeries.mul_inv_rev]
      simp only [gTerm, Dicc]
      calc (1 - X ^ (2 * k + 1)) * (X ^ (k * (k + 1)) * ((1 - X ^ (2 * k + 1))⁻¹ * (D k)⁻¹)) =
            ((1 - X ^ (2 * k + 1)) * (1 - X ^ (2 * k + 1))⁻¹) * (X ^ (k * (k + 1)) * (D k)⁻¹) := by ring
        _ = _ := by rw [hinv, one_mul]
    rw [show gTerm (k + 1) = X ^ (2 * k + 2) * rescale (-1 : ℚ) (nuTerm k) by
      rw [gTerm, Dicc, nterm, show (k + 1) * (k + 1 + 1) = (2 * k + 2) + k * (k + 1) by ring, pow_add]; ring]
    linear_combination X * hrel
  have tele : ∀ N, X * (∑ k ∈ range N, rescale (-1 : ℚ) (nuTerm k)) = (1 + X) * (∑ k ∈ range N, gTerm k) + gTerm N - 1 := fun N => by
    induction N with
    | zero => simp [gTerm]
    | succ N ih => rw [sum_range_succ, sum_range_succ, mul_add, ih, trel]; ring
  have gtail : coeff (n + 1) (gTerm (n + 1)) = 0 := by unfold gTerm; rw [coeff_X_pow_mul']; simp [show n + 1 < (n + 1) * (n + 1 + 1) by nlinarith]
  have h := congrArg (coeff (n + 1)) (tele (n + 1))
  simp only [add_mul, one_mul, map_add, map_sub, coeff_succ_X_mul, coeff_one, Nat.add_one_ne_zero, if_false, sub_zero, gtail, add_zero, map_sum, coeff_rescale, ← mul_sum] at h
  have ht : (∑ k ∈ range (n + 1), coeff (n + 1) (gTerm k)) = a376628 (n + 1) := by unfold a376628; symm; rw [sum_range_succ, gtail, add_zero]
  change (-1 : ℚ) ^ n * a053254 n = _ at h; rw [ht] at h
  change (-1 : ℚ) ^ n * a053254 n = a376628 (n + 1) + a376628 n at h
  have hh := congrArg (fun x : ℚ => (-1) ^ n * x) h
  rw [← mul_assoc, ← pow_add, ← two_mul] at hh; simp only [pow_mul, neg_one_sq, one_pow, one_mul] at hh
  simpa [add_comm] using hh
