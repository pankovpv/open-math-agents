import OMAStatements.S_oeis_a289404

open OMA.S_oeis_a289404 PowerSeries Finset

private lemma tn (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by by_cases h : p <;> simp [h]

private lemma cone (t : ℕ) : ∀ x y : ℤ, t ≤ x.natAbs + y.natAbs →
    state t x y = decide (x.natAbs + y.natAbs = t) := by
  induction t with
  | zero => intro x y _; simp only [state, decide_eq_decide]; omega
  | succ t ih =>
    intro x y h; unfold state step
    rw [ih x y (by omega), ih (x - 1) y (by omega), ih (x + 1) y (by omega), ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
    simp only [tn]; rw [if_neg (by omega)]
    by_cases he : x.natAbs + y.natAbs = t + 1
    · rw [decide_eq_true he]; split_ifs <;> first | decide | omega
    · rw [decide_eq_false he, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; decide

private lemma rec2 (n : ℕ) : a (n + 2) = 10 * a n + 1 := by
  have sw : ∀ t (x y : ℤ), state t y x = state t x y := fun t => by
    induction t with
    | zero => intro x y; simp [state, and_comm]
    | succ t ih => intro x y; unfold state step; rw [ih, ih (y - 1), ih (y + 1), ih y (x - 1), ih y (x + 1)]; congr 1; omega
  have dg : ∀ t (x : ℤ), state t x x = decide (2 * x.natAbs ≤ t) := fun t x => by
    induction t with
    | zero => simpa [two_mul] using cone 0 x x (Nat.zero_le _)
    | succ t ih =>
      by_cases h : 2 * x.natAbs ≤ t
      · unfold state step; rw [ih, decide_eq_true h, sw t x (x - 1), sw t x (x + 1), decide_eq_true (by omega)]
        cases state t x (x - 1) <;> cases state t x (x + 1) <;> decide
      · rw [cone (t + 1) x x (by omega)]; simp only [decide_eq_decide]; omega
  have sm (m : ℕ) : a m = ∑ k ∈ range (m / 2 + 1), 10 ^ k := by
    unfold a
    rw [sum_congr rfl (g := fun i => if m - i < m / 2 + 1 then 10 ^ (m - i) else 0) fun i hi => by
      rw [mem_range] at hi; rw [dg, tn]; split_ifs <;> first | rfl | omega]
    have hr := sum_range_reflect (fun k => if k < m / 2 + 1 then 10 ^ k else 0) (m + 1)
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero] at hr
    rw [hr, sum_ite, sum_const_zero, add_zero]; congr 1; ext k; simp; omega
  rw [sm, sm, show (n + 2) / 2 + 1 = (n / 2 + 1) + 1 by omega, sum_range_succ', mul_sum]
  simp [pow_succ', add_comm]

theorem OMA.solution : type_of% @OMA.S_oeis_a289404.main := by
  have a0 : a 0 = 1 := by decide
  have a1 : a 1 = 1 := by decide
  refine ⟨?_, fun n hn => ?_, fun n => ?_, fun n => ?_⟩
  · have h1 : PowerSeries.mk (fun n => (a n : ℤ)) * (1 - 10 * X ^ 2) = PowerSeries.mk (fun _ => 1) := by
      rw [mul_sub, mul_one, show (10 : ℤ⟦X⟧) = C 10 by rfl, mul_left_comm]
      ext n; simp only [map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk]
      match n with | 0 => simp [a0] | 1 => simp [a1] | n + 2 => simp [rec2]
    rw [mul_comm (1 - X), ← mul_assoc, h1]; ext n
    cases n with | zero => simp [mul_sub] | succ n => simp [mul_sub, coeff_succ_mul_X]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    change (a (k + 1 + 2) : ℤ) = a (k + 2) + 10 * a (k + 1) - 10 * a k
    rw [rec2 (k + 1), rec2 k]; push_cast; ring
  · induction n using Nat.twoStepInduction with
    | zero => simp [a0]; norm_num
    | one => simp [a1]; norm_num
    | more n ih _ =>
      rw [rec2, show ((n + 2 : ℕ) : ℚ) / 2 = (n : ℚ) / 2 + 1 by push_cast; ring, Int.floor_add_one,
        ← add_assoc, zpow_add_one₀ (by norm_num)]; push_cast; linarith
  · have hsq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    induction n using Nat.twoStepInduction with
    | zero => simp [a0]; linear_combination -hsq / 9
    | one => simp [a1]; ring
    | more n ih _ =>
      rw [rec2]; push_cast
      rw [ih, show n + 2 + 1 = (n + 1) + 2 by omega, pow_add (Real.sqrt 10) (n + 1) 2, pow_add (-1 : ℝ) n 2, hsq]; ring
