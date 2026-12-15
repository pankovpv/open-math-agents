import OMAStatements.S_mo_484780

open OMA.S_mo_484780

theorem OMA.solution : type_of% @OMA.S_mo_484780.main := by
  let ei (k : ℕ) : ℤ := if k.Prime then 5 else 1
  let e (k : ℕ) : ℝ := (ei k : ℝ)
  have he1 (k : ℕ) : 1 ≤ e k := by dsimp [e, ei]; split_ifs <;> norm_num
  have he5 (k : ℕ) : e k ≤ 5 := by dsimp [e, ei]; split_ifs <;> norm_num
  have hgs : Summable (fun j : ℕ => (1 / 8 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgv : ∑' j : ℕ, (1 / 8 : ℝ) ^ j = 8 / 7 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hsum (n : ℕ) : Summable (fun j : ℕ => e (n + j) * (1 / 8 : ℝ) ^ j) :=
    Summable.of_nonneg_of_le (fun j => by have := he1 (n + j); positivity)
      (fun j => by nlinarith [he5 (n + j), show (0 : ℝ) ≤ (1 / 8) ^ j by positivity]) (hgs.mul_left 5)
  let S (n : ℕ) : ℝ := ∑' j : ℕ, e (n + j) * (1 / 8 : ℝ) ^ j
  have hrec (n : ℕ) : S n = e n + S (n + 1) / 8 := by
    have h : ∑' b : ℕ, e (n + (b + 1)) * (1 / 8 : ℝ) ^ (b + 1) = S (n + 1) * (1 / 8) := by
      rw [← tsum_mul_right]; congr 1; ext j; rw [show n + (j + 1) = n + 1 + j by ring, pow_succ]; ring
    dsimp [S]; rw [(hsum n).tsum_eq_zero_add, h, add_zero, pow_zero, mul_one]; ring
  have hS1 (n : ℕ) : 8 / 7 ≤ S n := by
    rw [← hgv]; exact hgs.tsum_le_tsum (fun j => by nlinarith [he1 (n + j), show (0 : ℝ) ≤ (1 / 8) ^ j by positivity]) (hsum n)
  have hS5 (n : ℕ) : S n ≤ 40 / 7 := by
    rw [show (40 / 7 : ℝ) = ∑' j : ℕ, 5 * (1 / 8 : ℝ) ^ j by rw [tsum_mul_left, hgv]; norm_num]
    exact (hsum n).tsum_le_tsum (fun j => by nlinarith [he5 (n + j), show (0 : ℝ) ≤ (1 / 8) ^ j by positivity]) (hgs.mul_left 5)
  have hdec (n : ℕ) : ∃ N : ℤ, (8 : ℝ) ^ n * (S 0 / 8) = N + S n / 8 := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨N, hN⟩ := ih; refine ⟨8 * N + ei n, ?_⟩
      rw [pow_succ, mul_comm _ (8 : ℝ), mul_assoc, hN, hrec n]; push_cast; dsimp [e]; ring
  have hpp0 (x : ℝ) : positivePart x = 0 ↔ x ≤ 0 := by
    rw [positivePart, Real.sqrt_sq_eq_abs]
    exact ⟨fun h => by_contra fun hx => by rw [abs_of_pos (lt_of_not_ge hx)] at h; linarith,
      fun h => by rw [abs_of_nonpos h]; ring⟩
  have hppnn (x : ℝ) : 0 ≤ positivePart x := by
    rw [positivePart, Real.sqrt_sq_eq_abs]; linarith [neg_abs_le x]
  refine ⟨S 0 / 8, fun z => ?_⟩
  unfold primeZero
  rcases lt_or_ge z 0 with hz | hz
  · have hz' : (z : ℝ) < 0 := by exact_mod_cast hz
    have hne : positivePart (-(z : ℝ)) ≠ 0 := by rw [Ne, hpp0]; linarith
    exact ⟨fun h => False.elim (hne (by linarith [hppnn (Real.sin (2 * Real.pi * (8 : ℝ) ^ (z : ℝ) * (S 0 / 8))), hppnn (-(z : ℝ))])),
      fun h => by omega⟩
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    rw [(hpp0 (-((n : ℤ) : ℝ))).2 (by push_cast; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]), add_zero, hpp0,
      show ((n : ℤ) : ℝ) = (n : ℝ) by push_cast; rfl, Real.rpow_natCast]
    obtain ⟨N, hN⟩ := hdec n
    rw [show 2 * Real.pi * (8 : ℝ) ^ n * (S 0 / 8) = 2 * Real.pi * (S n / 8) + N * (2 * Real.pi) by rw [mul_assoc, hN]; ring,
      Real.sin_add_int_mul_two_pi]
    have hr := hrec n; have h1 := hS1 (n + 1); have h2 := hS5 (n + 1); have hpi := Real.pi_pos
    by_cases hp : n.Prime
    · have he : e n = 5 := by simp [e, ei, hp]
      have hs := Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi * (S n / 8) - Real.pi) (by rw [hr, he]; nlinarith) (by rw [hr, he]; nlinarith)
      rw [Real.sin_sub_pi] at hs; simp [hp]; linarith
    · have he : e n = 1 := by simp [e, ei, hp]
      have hs := Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi * (S n / 8)) (by rw [hr, he]; nlinarith) (by rw [hr, he]; nlinarith)
      simp [hp, not_le.2 hs]
