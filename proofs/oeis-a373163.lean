import OMAStatements.S_oeis_a373163
import Mathlib

open OMA.S_oeis_a373163 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a373163.main) := fun h => by
  have c1 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = 2 * (Real.pi / 3) by ring, Real.cos_two_mul, Real.cos_pi_div_three]; norm_num
  have c2 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    rw [show 4 * Real.pi / 3 = (1 : ℝ) * (2 * Real.pi) - 2 * Real.pi / 3 by ring]
    simpa only [Nat.cast_one] using (Real.cos_nat_mul_two_pi_sub (2 * Real.pi / 3) 1).trans c1
  have be (n : ℕ) (hn : 2 ≤ n) : 1 - 1 / (2 * (n : ℝ)) - 1 / (2 * (n : ℝ) ^ 2) + fraction n / (n : ℝ) ^ 3 = fraction n := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    let f (k : ℕ) : ℝ := Real.cos (2 * (k : ℝ) * Real.pi / 3) / (n : ℝ) ^ k
    have hs : Summable f := (summable_geometric_of_lt_one (r := (n : ℝ)⁻¹) (by positivity)
      (inv_lt_one_of_one_lt₀ (by linarith))).of_norm_bounded fun k => by
        rw [show f k = Real.cos (2 * (k : ℝ) * Real.pi / 3) * (n : ℝ)⁻¹ ^ k by simp [f, div_eq_mul_inv, inv_pow]]
        simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (n : ℝ)⁻¹ ^ k by positivity)]
        exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)
    have sh (k : ℕ) : f (k + 3) = f k / (n : ℝ) ^ 3 := by
      dsimp [f]; rw [Nat.cast_add, Nat.cast_ofNat, show 2 * ((k : ℝ) + 3) * Real.pi / 3 = 2 * k * Real.pi / 3 + 2 * Real.pi by ring,
        Real.cos_add_two_pi, pow_add, div_div]
    have hsum := hs.sum_add_tsum_nat_add 3; simp_rw [sh] at hsum; rw [tsum_div_const] at hsum
    change (∑ k ∈ Finset.range 3, f k) + fraction n / (n : ℝ) ^ 3 = fraction n at hsum
    have f0 : (∑ k ∈ Finset.range 3, f k) = 1 - 1 / (2 * (n : ℝ)) - 1 / (2 * (n : ℝ) ^ 2) := by
      norm_num [Finset.sum_range_succ, f, c1, c2, show (2 : ℝ) * 2 * Real.pi / 3 = 4 * Real.pi / 3 by ring]; field_simp; ring
    exact f0 ▸ hsum
  have h2 := be 2 (by decide); have h3 := be 3 (by decide); norm_num at h2 h3
  have hd := h 1 2 (by decide); simp only [Function.iterate_one, pow_one, fwdDiff] at hd
  change 0 ≤ -1 * (fraction 3 - fraction 2) at hd; linarith
