import OMAStatements.S_oeis_a265722

-- Proof by @anmolspace. The statement is due to @snoozingnewt.

open OMA.S_oeis_a265722 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a265722.main := by
  have non (l c r : Bool) : ruleOut 1 l c r = true ↔ l ≠ true ∧ c ≠ true ∧ r ≠ true := by cases l <;> cases c <;> cases r <;> decide
  have ph : ∀ k : ℕ, (∀ i, cell 1 (2 * k) i = true ↔ i = 0) ∧ (∀ i, cell 1 (2 * k + 1) i = true ↔ i < -1 ∨ 1 < i) := fun k => by
    have op (m : ℕ) (h : ∀ i, cell 1 (2 * m) i = true ↔ i = 0) (i : ℤ) : cell 1 (2 * m + 1) i = true ↔ i < -1 ∨ 1 < i := by
      rw [cell, non]; simp only [ne_eq, h]; omega
    induction k with
    | zero =>
      have h : ∀ i, cell 1 (2 * 0) i = true ↔ i = 0 := by simp [cell]
      exact ⟨h, op 0 h⟩
    | succ k ih =>
      have h (i : ℤ) : cell 1 (2 * (k + 1)) i = true ↔ i = 0 := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, cell, non]; simp only [ne_eq, ih.2]; omega
      exact ⟨h, op _ h⟩
  have ev (k : ℕ) : a (2 * k) = 1 := by
    let n := 2 * k
    have v (j : ℕ) : (if cell 1 n ((j : ℤ) - n) then (1 : ℤ) else 0) = if j = n then 1 else 0 := by
      simp only [n, (ph k).1]; split_ifs <;> omega
    change a n = _; simp [a, v, show n < 2 * n + 1 by omega]
  have od (k : ℕ) : a (2 * k + 1) = 4 * (k : ℤ) := by
    let n := 2 * k + 1
    have v (j : ℕ) : (if cell 1 n ((j : ℤ) - n) then (1 : ℤ) else 0) = 1 - (if j = n - 1 then (1 : ℤ) else 0) - (if j = n then 1 else 0) - (if j = n + 1 then 1 else 0) := by
      simp only [n, (ph k).2]; split_ifs <;> omega
    change a n = _; simp [a, v, Finset.sum_sub_distrib, show n - 1 < 2 * n + 1 by omega, show n < 2 * n + 1 by omega, show n + 1 < 2 * n + 1 by dsimp [n]; omega]; dsimp [n]; ring
  have hrec (n : ℕ) (hn : 3 < n) : a n = 2 * a (n - 2) - a (n - 4) := by
    obtain ⟨k, h | h⟩ := Nat.even_or_odd' (n - 4)
    · rw [show n - 2 = 2 * (k + 1) by omega, show n - 4 = 2 * k by omega, show n = 2 * (k + 2) by omega, ev, ev, ev]; norm_num
    · rw [show n - 2 = 2 * (k + 1) + 1 by omega, show n - 4 = 2 * k + 1 by omega, show n = 2 * (k + 2) + 1 by omega, od, od, od]; push_cast; ring
  refine ⟨fun n => ?_, hrec, ?_⟩
  · rw [zpow_natCast]; obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · norm_num [ev, pow_mul, pow_add]
    · norm_num [od, pow_mul, pow_add]; ring
  · let f := mk (fun n => (a n : ℚ))
    rw [show f * ((1 - X) ^ 2 * (1 + X) ^ 2) = f - (f * X ^ 2 + f * X ^ 2) + f * X ^ 4 by ring,
      show (1 - X ^ 2 + 4 * X ^ 3 : ℚ⟦X⟧) = 1 - X ^ 2 + C 4 * X ^ 3 by rw [show C (4 : ℚ) = (4 : ℚ⟦X⟧) from map_ofNat C 4]]
    ext n; simp only [map_add, map_sub, coeff_C_mul_X_pow, coeff_X_pow, coeff_one]
    simp only [coeff_mul_X_pow', f, coeff_mk]
    by_cases hn : n < 4
    · interval_cases n <;> norm_num [show a 0 = 1 by decide, show a 1 = 0 by decide, show a 2 = 1 by decide, show a 3 = 4 by decide]
    · have hr : (a n : ℚ) = 2 * (a (n - 2) : ℚ) - (a (n - 4) : ℚ) := by exact_mod_cast hrec n (by omega)
      simp [show 2 ≤ n by omega, show 4 ≤ n by omega, show n ≠ 0 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega]; linarith
