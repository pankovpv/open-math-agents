import OMAStatements.S_oeis_a115136

noncomputable section
open OMA.S_oeis_a115136 PowerSeries Finset

private lemma cat_eq : cat = 1 + 2 * X * cat ^ 2 := by
  have h := congrArg (rescale (2 : ℚ)) (congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one)
  simp only [map_add, map_one, map_mul, map_pow, map_X, rescale_X, map_ofNat] at h
  change cat ^ 2 * (2 * X) + 1 = cat at h; linear_combination -h

private lemma cat0 : constantCoeff cat = 1 := by
  simpa only [map_add, map_one, map_mul, constantCoeff_X, mul_zero, zero_mul, add_zero] using
    congrArg (constantCoeff (R := ℚ)) cat_eq

private def D (j : ℕ) : PowerSeries ℚ := (1 + 2 * (cat - 1) * (2 * cat) ^ j) * (1 + X)⁻¹

private lemma d_eq j : D j * (1 + X) = 1 + 2 * (cat - 1) * (2 * cat) ^ j := by
  rw [D, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one]

private lemma entry (j k : ℕ) : t j k = coeff k (D j) := by
  match j, k with
  | 0, k => rw [show D 0 = diagonal by rw [D, diagonal]; ring, t]
  | j + 1, 0 => rw [t, coeff_zero_eq_constantCoeff_apply, D]; simp [cat0, constantCoeff_inv, map_ofNat]
  | j + 1, k + 1 =>
    have hd : D (j + 1) = D (j + 2) * X + 2 * D j - 1 := sub_eq_zero.mp <|
      (mul_eq_zero.mp (show (D (j + 1) - (D (j + 2) * X + 2 * D j - 1)) * (1 + X) = 0 by
        linear_combination d_eq (j + 1) - X * d_eq (j + 2) - 2 * d_eq j + (4 * (cat - 1) * (2 * cat) ^ j) * cat_eq)).resolve_right
        fun e => by simpa using congrArg (constantCoeff (R := ℚ)) e
    rw [t, entry (j + 2) k, entry j (k + 1), hd, map_sub, map_add, coeff_succ_mul_X, coeff_one,
      if_neg (by omega : k + 1 ≠ 0), sub_zero, ← map_ofNat (C (R := ℚ)) 2, coeff_C_mul]
termination_by (k, j)

theorem OMA.solution : type_of% @OMA.S_oeis_a115136.main := by
  have htel n m (hm : m ≤ n) : 2 * ∑ k ∈ range (m + 1), t (n - k) k = t (n + 1 - m) m + 1 := by
    induction m with
    | zero =>
      have hl k : t k 0 = 1 := by rw [entry, coeff_zero_eq_constantCoeff_apply, D]; simp [cat0, constantCoeff_inv, map_ofNat]
      norm_num [hl]
    | succ m ih =>
      rw [sum_range_succ, mul_add, ih (by omega)]
      have e := t.eq_3 (n - (m + 1)) m
      rw [show n + 1 - (m + 1) = n - (m + 1) + 1 by omega, e, show n - (m + 1) + 2 = n + 1 - m by omega]; ring
  let F : PowerSeries ℚ := mk a
  let ones : PowerSeries ℚ := mk fun _ => 1
  have hgeq : ones * (1 - X) = 1 := by ext n; rw [mul_sub, mul_one, map_sub]; cases n <;> simp [ones, coeff_one]
  have hsum : F + F = D 1 + ones := by
    ext n; have h := htel n n le_rfl; rw [show n + 1 - n = 1 by omega, entry] at h
    simp only [map_add, F, ones, coeff_mk]; change a n + a n = _; unfold a; linarith
  have hgen : X * (1 - X ^ 2) * F = (1 - 2 * X) * (1 - X) * cat + (2 * X - 1) := by
    have heq : (1 - X ^ 2) * F - (1 + 2 * (1 - X) * (cat - 1) * cat) = 0 :=
      (mul_eq_zero.mp (show (2 : PowerSeries ℚ) * ((1 - X ^ 2) * F - (1 + 2 * (1 - X) * (cat - 1) * cat)) = 0 by
        linear_combination (1 - X ^ 2) * hsum + (1 - X) * d_eq 1 + (1 + X) * hgeq)).resolve_left
        fun z => by have c := congrArg (constantCoeff (R := ℚ)) z; norm_num [map_ofNat] at c
    linear_combination X * heq + (X - 1) * cat_eq
  have d2 : derivative ℚ (2 : PowerSeries ℚ) = 0 := by rw [← map_ofNat (C (R := ℚ)) 2, derivative_C]
  have diff := congrArg (derivative ℚ) cat_eq
  simp only [map_add, Derivation.leibniz, derivative_X, derivative_one, derivative_pow, smul_eq_mul, d2] at diff
  norm_num at diff
  have co : X * (1 - 8 * X) * derivative ℚ cat + (1 - 4 * X) * cat = 1 := by
    linear_combination X * (1 - 4 * X * cat) * diff + (4 * cat * X + 8 * derivative ℚ cat * X ^ 2 + 1) * cat_eq
  have df := congrArg (derivative ℚ) hgen
  simp only [map_add, map_sub, Derivation.leibniz, derivative_X, derivative_one, derivative_pow, smul_eq_mul, d2] at df
  norm_num at df
  let p : PowerSeries ℚ := (X - 1) ^ 2 * (X + 1) * (2 * X - 1) * (8 * X - 1)
  let q : PowerSeries ℚ := (X - 1) ^ 2 * (24 * X ^ 3 - 16 * X ^ 2 - 11 * X + 2)
  let r : PowerSeries ℚ := 20 * X ^ 3 - 12 * X ^ 2 - 3 * X + 2
  have hode : X * p * derivative ℚ F + q * F = r := sub_eq_zero.mp <|
    (mul_eq_zero.mp (show X * (X * p * derivative ℚ F + q * F - r) = 0 by
      linear_combination (norm := (dsimp only [p, q, r]; ring))
        (-X * (X - 1) * (2 * X - 1) * (8 * X - 1)) * df + (X - 1) ^ 2 * (2 * X - 1) ^ 2 * co +
          (24 * X ^ 3 - 14 * X ^ 2 - 4 * X + 1) * hgen)).resolve_left X_ne_zero
  let part (j : ℕ) (s b : ℚ) := (C s * (derivative ℚ F * X) + C b * F) * X ^ j
  have hpc n j s b (hj : j ≤ n) : coeff n (part j s b) = (s * ((n : ℚ) - j) + b) * a (n - j) := by
    have he m : coeff m (derivative ℚ F * X) = (m : ℚ) * a m := by
      rw [← pow_one (X : PowerSeries ℚ), coeff_mul_X_pow']
      cases m with | zero => simp | succ m => simp [coeff_derivative, F, mul_comm]
    dsimp only [part, F]; rw [coeff_mul_X_pow', if_pos hj, map_add, coeff_C_mul, coeff_C_mul, he, coeff_mk, Nat.cast_sub hj]; ring
  intro n hn
  have h : part 0 1 2 + part 1 (-11) (-15) + part 2 25 8 + part 3 (-5) 45 +
      part 4 (-26) (-64) + part 5 16 24 = r := by
    dsimp only [part]; simp only [map_neg, map_ofNat, map_one]
    linear_combination (norm := (dsimp only [p, q]; ring)) hode
  have v := congrArg (coeff n) h
  have hcr : coeff n r = 0 := by
    rw [show r = C (20 : ℚ) * X ^ 3 - C (12 : ℚ) * X ^ 2 - C (3 : ℚ) * X ^ 1 + C (2 : ℚ) * X ^ 0 by
      simp only [r, map_ofNat, pow_one, pow_zero, mul_one]]
    simp (disch := omega) only [map_add, map_sub, coeff_C_mul_X_pow, if_neg, zero_sub, add_zero, sub_zero]
  simp only [map_add, hcr] at v
  simp (disch := omega) only [hpc] at v
  norm_num at v; linear_combination v
