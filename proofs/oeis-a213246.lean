import OMAStatements.S_oeis_a213246
import Mathlib

open PowerSeries OMA.S_oeis_a213246

private lemma cpow (n : ℕ) (hn : n ≠ 0) : a n = (2 ^ n - 1) / Nat.gcd (2 ^ n - 1) 9 := by
  classical
  have e : {x : GaloisField 2 n // x ≠ 0 ∧ ∃ y : GaloisField 2 n, y ^ 9 = x} ≃
      (powMonoidHom 9 : (GaloisField 2 n)ˣ →* (GaloisField 2 n)ˣ).range :=
    { toFun := fun x => ⟨Units.mk0 x.1 x.2.1, let ⟨y, hy⟩ := x.2.2;
        ⟨Units.mk0 y (by rintro rfl; exact x.2.1 (by rw [← hy]; simp)), Units.ext (by simp [hy])⟩⟩
      invFun := fun u => ⟨u.1, u.1.ne_zero, let ⟨v, hv⟩ := u.2; ⟨v, by rw [← hv]; simp⟩⟩
      left_inv := fun _ => by ext; simp
      right_inv := fun _ => by ext; simp }
  unfold a
  rw [Nat.card_congr e, IsCyclic.card_powMonoidHom_range, Nat.card_units, GaloisField.card 2 n hn]

private lemma recur (n : ℕ) (hn : 12 < n) : (a n : ℤ) = 65 * a (n - 6) - 64 * a (n - 12) := by
  have gper (m : ℕ) : Nat.gcd (2 ^ (m + 6) - 1) 9 = Nat.gcd (2 ^ m - 1) 9 := by
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [show 2 ^ (m + 6) - 1 = (2 ^ m - 1) + (2 ^ m * 7) * 9 by rw [pow_add]; norm_num; omega, Nat.gcd_add_mul_right_left]
  have ma (k : ℕ) (hk : k ≠ 0) : ((Nat.gcd (2 ^ k - 1) 9 : ℕ) : ℤ) * a k = 2 ^ k - 1 := by
    rw [cpow k hk, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    push_cast [Nat.cast_sub h1]; ring
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
  rw [show m + 12 - 6 = m + 6 by omega, show m + 12 - 12 = m by omega]
  have g1 := gper m
  have g2 : Nat.gcd (2 ^ (m + 12) - 1) 9 = Nat.gcd (2 ^ (m + 6) - 1) 9 := gper (m + 6)
  have h0 := ma m (by omega); have h1 := ma (m + 6) (by omega); have h2 := ma (m + 12) (by omega)
  rw [g2, g1] at h2; rw [g1] at h1
  apply mul_left_cancel₀ (show ((Nat.gcd (2 ^ m - 1) 9 : ℕ) : ℤ) ≠ 0 by exact_mod_cast (Nat.gcd_pos_of_pos_right _ (by norm_num)).ne')
  rw [h2, mul_sub, mul_left_comm, h1, mul_left_comm, h0, pow_add, pow_add]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a213246.main := by
  refine ⟨recur, ?_⟩
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp),
    show ((X - 1) * (X + 1) * (2 * X - 1) * (2 * X + 1) * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) * (4 * X ^ 2 - 2 * X + 1) * (4 * X ^ 2 + 2 * X + 1) : ℚ⟦X⟧) =
      1 - C (65 : ℚ) * X ^ 6 + C (64 : ℚ) * X ^ 12 by rw [map_ofNat C 65, map_ofNat C 64]; ring,
    show (X * (2 * X ^ 2 - X + 1) * (16 * X ^ 8 + 16 * X ^ 7 + 28 * X ^ 6 + 16 * X ^ 5 + 25 * X ^ 4 + 8 * X ^ 3 + 7 * X ^ 2 + 2 * X + 1) : ℚ⟦X⟧) =
      X ^ 1 + X ^ 2 + C (7 : ℚ) * X ^ 3 + C (5 : ℚ) * X ^ 4 + C (31 : ℚ) * X ^ 5 + C (7 : ℚ) * X ^ 6 + C (62 : ℚ) * X ^ 7 + C (20 : ℚ) * X ^ 8 + C (56 : ℚ) * X ^ 9 + C (16 : ℚ) * X ^ 10 + C (32 : ℚ) * X ^ 11 by
      rw [map_ofNat C 5, map_ofNat C 7, map_ofNat C 16, map_ofNat C 20, map_ofNat C 31, map_ofNat C 32, map_ofNat C 56, map_ofNat C 62]; ring]
  ext n
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, coeff_mul_C, coeff_mk, coeff_mul_X_pow', coeff_X_pow]
  by_cases hn : n ≤ 12
  · interval_cases n <;> norm_num [cpow]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
    have := recur (m + 13) (by omega)
    rw [show m + 13 - 6 = m + 7 by omega, show m + 13 - 12 = m + 1 by omega] at this
    simp; have h := congrArg (Int.cast : ℤ → ℚ) this; push_cast at h; rw [h]; ring
