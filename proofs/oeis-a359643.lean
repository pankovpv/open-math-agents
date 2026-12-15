import OMAStatements.S_oeis_a359643

open PowerSeries OMA.S_oeis_a359643 in
theorem OMA.solution : type_of% @OMA.S_oeis_a359643.main := by
  let b (k : ℕ) : ℚ := ((4 * k).choose k : ℚ) / k.factorial
  let θ (f : PowerSeries ℚ) := X * d⁄dX ℚ f
  have hct (f : PowerSeries ℚ) (n : ℕ) : coeff n (θ f) = (n : ℚ) * coeff n f := by
    rcases n with _ | m
    · simp [θ]
    · rw [show θ f = X * d⁄dX ℚ f from rfl, coeff_succ_X_mul, coeff_derivative]; push_cast; ring
  let B := mk b
  have hB : C (27 : ℚ) * θ (θ (θ (θ B))) + C 6 * θ (θ B) -
      (C 27 * θ (θ (θ B)) + C 256 * (X * θ (θ (θ B))) + C 384 * (X * θ (θ B)) +
       C 176 * (X * θ B) + C 24 * (X * B)) = 0 := by
    ext n; rcases n with _ | m
    · simp [θ]
    · have hbs : 3 * (3 * (m : ℚ) + 1) * (3 * m + 2) * ((m : ℚ) + 1) ^ 2 * b (m + 1) =
          4 * (4 * (m : ℚ) + 1) * (4 * m + 2) * (4 * m + 3) * b m := by
        dsimp only [b]
        rw [Nat.cast_choose ℚ (by omega : m + 1 ≤ 4 * (m + 1)), Nat.cast_choose ℚ (by omega : m ≤ 4 * m),
          show 4 * (m + 1) - (m + 1) = 3 * (m + 1) by omega, show 4 * m - m = 3 * m by omega]
        simp only [Nat.mul_add, Nat.mul_one, Nat.factorial_succ]; push_cast; field_simp; ring
      simp only [map_add, map_sub, map_zero, coeff_C_mul, hct, coeff_succ_X_mul, B, coeff_mk]
      push_cast; linear_combination hbs
  let F := exp ℚ * B
  have hA : C (27 : ℚ) * θ (θ (θ (θ F))) + C 6 * θ (θ F) + C 930 * (X * (X * θ (θ F))) +
      C 1779 * (X * (X * θ F)) + C 930 * (X * (X * F)) + C 283 * (X * (X * (X * (X * F)))) -
      (C 27 * θ (θ (θ F)) + C 364 * (X * θ (θ (θ F))) + C 465 * (X * θ (θ F)) +
       C 215 * (X * θ F) + C 30 * (X * F) + C 876 * (X * (X * (X * θ F))) +
       C 1287 * (X * (X * (X * F)))) = 0 := by
    have hE : d⁄dX ℚ (exp ℚ) = exp ℚ := derivative_exp ℚ
    simp only [θ, F, Derivation.leibniz, derivative_X, smul_eq_mul, hE, map_add, map_ofNat,
      Derivation.map_one_eq_zero, map_zero] at hB ⊢
    linear_combination exp ℚ * hB
  let c (m : ℕ) : ℚ := coeff m F
  have hrec (m : ℕ) :
      (27 * (m : ℚ) ^ 4 + 405 * m ^ 3 + 2274 * m ^ 2 + 5664 * m + 5280) * c (m + 4) +
      (-364 * (m : ℚ) ^ 3 - 3741 * m ^ 2 - 12833 * m - 14688) * c (m + 3) +
      (930 * (m : ℚ) ^ 2 + 5499 * m + 8208) * c (m + 2) +
      (-876 * (m : ℚ) - 2163) * c (m + 1) + 283 * c m = 0 := by
    have hc := congrArg (coeff (m + 4)) hA
    simp only [θ, map_add, map_sub, map_zero, coeff_C_mul, coeff_succ_X_mul, coeff_derivative] at hc
    push_cast at hc; dsimp only [c]; linear_combination hc
  have ha (n : ℕ) : ((a n : ℤ) : ℚ) = n.factorial * c n := by
    dsimp only [c, F, B]; unfold a
    rw [mul_comm (exp ℚ), coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    push_cast
    exact Finset.sum_congr rfl fun k hk => by
      rw [coeff_mk, coeff_exp, Nat.cast_choose ℚ (by have := Finset.mem_range.mp hk; omega)]
      simp only [b, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]; field_simp
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 5 ≤ n)
  simp only [Nat.reduceSubDiff, Nat.add_sub_cancel_right]
  apply Int.cast_injective (α := ℚ)
  push_cast; rw [ha, ha, ha, ha, ha, ha]
  have h1 := hrec (m + 1); have h0 := hrec m
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1; push_cast at h1
  simp only [Nat.factorial_succ]; push_cast
  linear_combination (27 * (m.factorial : ℚ) * (m + 1) * (m + 2) * (m + 3) * (m + 4)) * h1 +
    (391 * (m.factorial : ℚ) * (m + 1) * (m + 2) * (m + 3)) * h0
