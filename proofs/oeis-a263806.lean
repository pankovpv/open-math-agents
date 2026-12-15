import OMAStatements.S_oeis_a263806

-- Credit: @anmolspace
-- Colin Barker's Rule 157 conjectures, with the statement by @snoozingnewt.

open OMA.S_oeis_a263806

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a263806.main := by
  have hrt (l c r : Bool) : ruleOut 157 l c r = true ↔
      (l = true ∧ (c = true ↔ r = true)) ∨ (¬l = true ∧ (c = true ∨ ¬r = true)) := by
    cases l <;> cases c <;> cases r <;> decide
  have hrl : ∀ n, 0 < n → ∀ i : ℤ, cell 157 n i = true ↔ i < -(n : ℤ) ∨ 0 ≤ i ∨ -(n : ℤ) < i ∧ i % 2 = 0 := by
    intro n; induction n with
    | zero => omega
    | succ n ih =>
      intro _ i
      rcases n with _ | n
      · simp only [cell, hrt, decide_eq_true_eq]; omega
      · change ruleOut 157 (cell 157 (n + 1) (i - 1)) (cell 157 (n + 1) i) (cell 157 (n + 1) (i + 1)) = true ↔ _
        simp only [hrt, ih (by omega), Nat.cast_succ]; omega
  let w (n j : ℕ) : ℤ := if cell 157 n ((j : ℤ) - n) then (2 : ℤ) ^ (2 * n - j) else 0
  let ex (n : ℕ) : ℤ := if n % 2 = 0 then (2 : ℤ) ^ (2 * n + 1) else 0
  have hab (n : ℕ) (hn : 0 < n) : a (n + 1) = 2 * a n + 1 + ex n := by
    change (∑ j ∈ Finset.range (2 * (n + 1) + 1), w (n + 1) j) = 2 * (∑ j ∈ Finset.range (2 * n + 1), w n j) + 1 + ex n
    have hw0 (m : ℕ) (hm : 0 < m) : w m 0 = 0 := by
      dsimp only [w]; simp only [hrl m hm, Nat.cast_zero, zero_sub]; split_ifs <;> omega
    have hw1 : w (n + 1) 1 = ex n := by
      dsimp only [w, ex]; simp only [hrl (n + 1) (by omega), Nat.cast_one, Nat.cast_add]
      rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]; split_ifs <;> omega
    have hwl : w (n + 1) (2 * n + 2) = 1 := by
      dsimp only [w]; rw [show 2 * (n + 1) - (2 * n + 2) = 0 by omega, pow_zero]
      simp only [hrl (n + 1) (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; split_ifs <;> omega
    rw [show 2 * (n + 1) + 1 = 2 * n + 2 + 1 by omega, Finset.sum_range_succ, hwl,
      Finset.sum_range_succ' (fun j => w (n + 1) j) (2 * n + 1),
      Finset.sum_range_succ' (fun j => w (n + 1) (j + 1)) (2 * n),
      Finset.sum_range_succ' (w n) (2 * n), hw0 n hn, hw0 (n + 1) (by omega), hw1, add_zero, add_zero, Finset.mul_sum,
      Finset.sum_congr rfl fun j hj => show w (n + 1) (j + 1 + 1) = 2 * w n (j + 1) by
        have := Finset.mem_range.mp hj
        dsimp only [w]; simp only [hrl (n + 1) (by omega), hrl n hn, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
        rw [show 2 * (n + 1) - (j + 1 + 1) = 2 * n - (j + 1) + 1 by omega, pow_succ]; split_ifs <;> omega]
    ring
  have htd (n : ℕ) (hn : 0 < n) : a (n + 3) - 2 * a (n + 2) - 16 * a (n + 1) + 32 * a n = -15 := by
    have h0 := hab n hn; have h2 := hab (n + 2) (by omega)
    have hex : ex (n + 2) = 16 * ex n := by
      dsimp only [ex]; rw [show (n + 2) % 2 = n % 2 by omega, show 2 * (n + 2) + 1 = 2 * n + 1 + 4 by omega, pow_add]
      split <;> ring
    rw [hex] at h2; linarith
  have hrec (n : ℕ) (hn : 4 < n) : a n = 3 * a (n - 1) + 14 * a (n - 2) - 48 * a (n - 3) + 32 * a (n - 4) := by
    obtain ⟨q, rfl⟩ : ∃ q, n = q + 5 := ⟨n - 5, by omega⟩
    have h1 := htd (q + 1) (by omega); have h2 := htd (q + 2) (by omega)
    simp only [show q + 5 - 1 = q + 4 by omega, show q + 5 - 2 = q + 3 by omega,
      show q + 5 - 3 = q + 2 by omega, show q + 5 - 4 = q + 1 by omega]; linarith
  refine ⟨hrec, ?_⟩
  let F : PowerSeries ℚ := mk fun n => (a n : ℚ)
  change F * _ = _
  rw [show F * ((1 - X) * (1 - 2 * X) * (1 - 4 * X) * (1 + 4 * X)) =
      F - 3 • (F * X ^ 1) - 14 • (F * X ^ 2) + 48 • (F * X ^ 3) - 32 • (F * X ^ 4) by simp only [nsmul_eq_mul]; ring,
    show (1 - 16 * X ^ 2 + 32 * X ^ 3 - 32 * X ^ 4 : PowerSeries ℚ) =
      1 - 16 • X ^ 2 + 32 • X ^ 3 - 32 • X ^ 4 by simp only [nsmul_eq_mul, Nat.cast_ofNat]]
  ext n
  simp only [map_sub, map_add, map_nsmul, coeff_mul_X_pow', F, coeff_mk, coeff_one, coeff_X_pow]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  by_cases h : 4 < n
  · simp (disch := omega) only [if_pos, if_neg, mul_zero, sub_zero, add_zero]
    have hr : (a n : ℚ) = 3 * (a (n - 1) : ℚ) + 14 * (a (n - 2) : ℚ) - 48 * (a (n - 3) : ℚ) + 32 * (a (n - 4) : ℚ) := by
      exact_mod_cast hrec n h
    linarith
  · obtain ⟨h0, h1, h2, h3, h4⟩ : a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 7 ∧ a 3 = 47 ∧ a 4 = 95 := by decide +kernel
    interval_cases n <;> norm_num [h0, h1, h2, h3, h4]
