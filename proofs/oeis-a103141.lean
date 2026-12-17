import OMAStatements.S_oeis_a103141
import Mathlib

open Polynomial in
private lemma pc (k i : ℕ) :
    (((1 : ℚ[X]) + X + X ^ 2 + X ^ 3) ^ k).coeff i =
      ∑ j ∈ Finset.range (i + 1), (k.choose j : ℚ) * ((3 * k - 2 * j).choose (i - j) : ℚ) * (-2) ^ j := by
  rw [show ((1 : ℚ[X]) + X + X ^ 2 + X ^ 3) = C (-2) * X * (1 + X) + (1 + X) ^ 3 by simp only [map_neg, C_ofNat]; ring,
    add_pow, finsetSum_coeff]
  let f (m : ℕ) : ℚ := (k.choose m : ℚ) * ((3 * k - 2 * m).choose (i - m) : ℚ) * (-2) ^ m
  rw [Finset.sum_congr rfl fun m hm => show
      ((C (-2 : ℚ) * X * (1 + X)) ^ m * ((1 + X) ^ 3) ^ (k - m) * (k.choose m : ℚ[X])).coeff i =
        if m ≤ i then f m else 0 by
    have := Finset.mem_range.mp hm
    rw [show (C (-2 : ℚ) * X * (1 + X)) ^ m * ((1 + X) ^ 3) ^ (k - m) * (k.choose m : ℚ[X]) =
        C ((-2 : ℚ) ^ m * (k.choose m : ℚ)) * (X ^ m * (1 + X) ^ (3 * k - 2 * m)) by
      rw [← show m + 3 * (k - m) = 3 * k - 2 * m by omega, pow_add, pow_mul, C_mul, C_pow,
        ← C_eq_natCast, mul_pow, mul_pow]; ring, coeff_C_mul, coeff_X_pow_mul']
    split_ifs
    · rw [coeff_one_add_X_pow]; dsimp [f]; ring
    · simp]
  change (∑ m ∈ Finset.range (k + 1), if m ≤ i then f m else 0) = ∑ m ∈ Finset.range (i + 1), f m
  have he : (∑ m ∈ Finset.range (i + 1), if m ≤ i then f m else 0) = ∑ m ∈ Finset.range (i + 1), f m :=
    Finset.sum_congr rfl fun m hm => if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  rw [← he]
  by_cases hki : k ≤ i
  · exact Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun m _ hm => by
      simp [f, Nat.choose_eq_zero_of_lt (show k < m by simp at hm; omega)]
  · exact (Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun m _ hm =>
      if_neg (by simp at hm; omega)).symm

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a103141.main := fun n k hk => by
  have hi : ((1 : ℚ⟦X⟧) - X)⁻¹ = mk 1 :=
    ((PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr (mk_one_mul_one_sub_eq_one ℚ)).symm
  unfold OMA.S_oeis_a103141.T
  rw [show ((1 : ℚ⟦X⟧) - X)⁻¹ * (X * (1 + X + X ^ 2 + X ^ 3) * ((1 : ℚ⟦X⟧) - X)⁻¹) ^ k =
      X ^ k * ((1 + X + X ^ 2 + X ^ 3) ^ k * ((1 : ℚ⟦X⟧) - X)⁻¹ ^ (k + 1)) by rw [mul_pow, mul_pow]; ring,
    coeff_X_pow_mul', if_pos hk, hi, mk_one_pow_eq_mk_choose_add, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [show ((1 : ℚ⟦X⟧) + X + X ^ 2 + X ^ 3) = (((1 : Polynomial ℚ) + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 : Polynomial ℚ) : ℚ⟦X⟧) by simp,
    ← Polynomial.coe_pow, Polynomial.coeff_coe, pc, coeff_mk, show k + (n - k - i) = n - i by omega, mul_comm]
