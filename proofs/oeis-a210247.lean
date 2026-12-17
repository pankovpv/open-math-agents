import OMAStatements.S_oeis_a210247

-- Robert Israel's counterexample to Kurkov's conjecture (OEIS A210247, 2018); first Lean disproof #28343.
open OMA.S_oeis_a210247 Filter

private def inc (n k : ℕ) : ℤ := ((2 * k + 2) ^ n : ℕ) - 3 * ((2 * k + 1) ^ n : ℕ)

private def num (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => 9 * num n k + inc n k

private noncomputable def ps (n k : ℕ) : ℝ := ∑ i ∈ Finset.range (2 * k), term n (i + 1)

private lemma np (n k : ℕ) : ps n (k + 1) = ps n k + (inc n k : ℝ) / 9 ^ (k + 1) := by
  unfold ps
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [term, inc, pow_succ (-1 / 3 : ℝ), pow_mul (-1 / 3 : ℝ) 2 k, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat, Nat.cast_pow, Nat.cast_succ, Nat.cast_mul]
  norm_num [show (-1 / 3 : ℝ) ^ 2 = 1 / 9 by norm_num, div_pow, pow_succ (9 : ℝ) k]; ring

private lemma sc (n k : ℕ) : ps n k = (num n k : ℝ) / 9 ^ k := by
  induction k with
  | zero => simp [ps, num]
  | succ k ih => rw [np, ih, num, Int.cast_add, Int.cast_mul, Int.cast_ofNat, pow_succ]; field_simp

private lemma lat (n k : ℕ) (hk : 1000 ≤ k) (hr : (2002 : ℕ) ^ n ≤ 3 * 2001 ^ n) : inc n k ≤ 0 := by
  have p := Nat.pow_le_pow_left (show (2 * k + 2) * 2001 ≤ 2002 * (2 * k + 1) by omega) n
  rw [mul_pow, mul_pow] at p
  have q := p.trans (Nat.mul_le_mul_right ((2 * k + 1) ^ n) hr)
  rw [mul_assoc, mul_comm (2001 ^ n), ← mul_assoc] at q
  exact sub_nonpos.mpr (by exact_mod_cast Nat.le_of_mul_le_mul_right q (by positivity : 0 < 2001 ^ n))

private lemma neg (n : ℕ) (hp : num n 1000 < 0) (hr : (2002 : ℕ) ^ n ≤ 3 * 2001 ^ n) : polylog n < 0 := by
  have ht : Tendsto (ps n) atTop (nhds (polylog n)) :=
    ((summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one n (r := (-1 / 3 : ℝ))
      (by norm_num))).hasSum.tendsto_sum_nat.comp (tendsto_atTop_mono (fun k => show k ≤ 2 * k by omega) tendsto_id)
  have bd : polylog n ≤ ps n 1000 := le_of_tendsto ht <| by
    filter_upwards [eventually_ge_atTop 1000] with k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [np]; exact (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
        (by exact_mod_cast lat n k hk hr) (by positivity))).trans ih
  rw [sc] at bd
  exact bd.trans_lt (div_neg_of_neg_of_pos (by exact_mod_cast hp) (by positivity))

set_option maxRecDepth 24576 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a210247.main) := fun h => by
  have h1 : a 578 = -1 := by simp [a, neg 578 (by decide +kernel) (by decide +kernel)]
  have h2 : a 606 = -1 := by simp [a, neg 606 (by decide +kernel) (by decide +kernel)]
  have := h 578; change a 606 = -a 578 at this; rw [h1, h2] at this; norm_num at this
