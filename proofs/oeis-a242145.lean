import OMAStatements.S_oeis_a242145

open OMA.S_oeis_a242145 PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a242145.main := by
  let bin6 (x : ℚ) := x * (x - 1) * (x - 2) * (x - 3) * (x - 4) * (x - 5) / 720
  let total (x : ℚ) := bin6 (3 * x + 6) - 6 * bin6 (2 * x + 5) + 15 * bin6 (x + 4)
  have count (n : ℕ) : (a n : ℚ) = total n := by
    let box : ℚ⟦X⟧ := ∑ i ∈ range (n + 1), X ^ i
    let geom : ℚ⟦X⟧ := mk 1
    have hbp : box ^ 6 = ∑ x : Fin 6 → Fin (n + 1), (X : ℚ⟦X⟧) ^ (∑ j, (x j : ℕ)) := by
      simpa only [Fin.sum_univ_eq_sum_range, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum, box] using
        Fintype.prod_sum fun (_ : Fin 6) (d : Fin (n + 1)) => (X : ℚ⟦X⟧) ^ d.1
    have hgi (x : Fin 6 → Fin (n + 1)) : good x ↔ (∑ j : Fin 6, (x j : ℕ)) ≤ 3 * n := by
      simp only [good, decide_eq_true_eq, Nat.lt_one_iff, forall_eq, zero_add, sum_fin_eq_sum_range]; rfl
    have hcc : (a n : ℚ) = coeff (3 * n) (geom * box ^ 6) := by
      rw [hbp, mul_sum, map_sum]; simp only [coeff_mul_X_pow', geom, coeff_mk, Pi.one_apply, sum_boole]; simp [a, hgi]
    have hbd : box = geom * (1 - X ^ (n + 1)) := by
      have h : geom * (1 - X) = 1 := mk_one_mul_one_sub_eq_one ℚ
      rw [← geom_sum_mul_neg (X : ℚ⟦X⟧) (n + 1), mul_left_comm, h, mul_one]
    have hcf : coeff (3 * n) (geom * box ^ 6) = ((3 * n + 6).choose 6 : ℚ) - 6 * ((2 * n + 5).choose 6 : ℚ) + 15 * ((n + 4).choose 6 : ℚ) := by
      let K := n + 1; let B := geom ^ 7
      have he : geom * box ^ 6 = B - 6 • (B * X ^ K) + 15 • (B * X ^ (K * 2)) - 20 • (B * X ^ (K * 3)) + 15 • (B * X ^ (K * 4)) - 6 • (B * X ^ (K * 5)) + B * X ^ (K * 6) := by
        rw [hbd]; simp only [B, K, pow_mul, nsmul_eq_mul]; ring
      have hg7 (k : ℕ) : coeff k B = ((k + 6).choose 6 : ℚ) := by rw [show B = PowerSeries.mk 1 ^ 7 from rfl, mk_one_pow_eq_mk_choose_add ℚ 6, coeff_mk, Nat.add_comm]
      simp only [he, map_add, map_sub, map_nsmul]
      simp only [nsmul_eq_mul, coeff_mul_X_pow', hg7, K]
      by_cases hn : n < 2
      · interval_cases n <;> norm_num [Nat.choose]
      · simp (disch := omega) only [if_pos, if_neg, mul_zero, sub_zero, add_zero]
        rw [show 3 * n - (n + 1) + 6 = 2 * n + 5 by omega, show 3 * n - (n + 1) * 2 + 6 = n + 4 by omega]; norm_num
    have ch6 (k : ℕ) : (k.choose 6 : ℚ) = bin6 k := by
      rw [Nat.cast_choose_eq_descPochhammer_div ℚ]; norm_num [bin6, descPochhammer_succ_eval, descPochhammer_zero, Nat.factorial]
    rw [hcc, hcf]; simp [ch6, total]
  have hrec (n : ℕ) (hn : 8 ≤ n) : (a n : ℚ) = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4) + 21 * a (n - 5) - 7 * a (n - 6) + a (n - 7) := by
    simp (disch := omega) only [count, Nat.cast_sub, Nat.cast_ofNat, Nat.cast_one, total, bin6]; ring
  refine ⟨?_, hrec⟩
  let A : ℚ⟦X⟧ := mk fun n => if n < 1 then 0 else (a n : ℚ)
  change A * (1 - X) ^ 7 = _
  rw [show A * (1 - X) ^ 7 = A - C 7 * (A * X ^ 1) + C 21 * (A * X ^ 2) - C 35 * (A * X ^ 3) + C 35 * (A * X ^ 4) - C 21 * (A * X ^ 5) + C 7 * (A * X ^ 6) - A * X ^ 7 by simp only [map_ofNat]; ring,
    show (X : ℚ⟦X⟧) * (42 + 141 * X + 175 * X ^ 2 - 13 * X ^ 3 + 21 * X ^ 4 - 7 * X ^ 5 + X ^ 6) = C 42 * X ^ 1 + C 141 * X ^ 2 + C 175 * X ^ 3 - C 13 * X ^ 4 + C 21 * X ^ 5 - C 7 * X ^ 6 + C 1 * X ^ 7 by simp only [map_ofNat, map_one]; ring]
  ext n; simp only [map_add, map_sub, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', A, coeff_mk]
  by_cases sm : n ≤ 7
  · interval_cases n <;> norm_num [count, total, bin6]
  · simp (disch := omega) only [if_pos, if_neg]; linarith [hrec n (by omega)]
