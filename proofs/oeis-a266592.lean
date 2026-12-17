import OMAStatements.S_oeis_a266592
open OMA.S_oeis_a266592 PowerSeries

private lemma st (t : ℕ) : ∀ i : ℤ, state (t + 2) i = true ↔
    t % 2 = 0 ∧ -1 ≤ i ∧ i ≤ 1 ∨ t % 2 = 1 ∧ (i < -2 ∨ 2 < i) := by
  have eca_iff : ∀ l c r : Bool, eca 37 l c r = true ↔ (l = true ↔ r = true) ∧ ¬(l = true ∧ c = true) := by decide
  have r1 (i : ℤ) : state 1 i = true ↔ i ≠ -1 ∧ i ≠ 1 := by simp only [state, eca_iff, decide_eq_true_eq]; omega
  induction t with
  | zero => intro i; show state 2 i = true ↔ _; rw [state, eca_iff, r1, r1, r1]; omega
  | succ t ih => intro i; rw [state, eca_iff]; simp only [ih]; omega

private lemma astep (n : ℕ) : (2 * a (n + 2) : ℤ) = 20 * a (n + 1) + 1 + (-1) ^ n := by
  have h : a (n + 2) = 10 * a (n + 1) + if state (n + 2) 0 then 1 else 0 := by
    unfold a; rw [Finset.sum_range_succ, Finset.mul_sum, Nat.sub_self]; congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Nat.succ_sub (Finset.mem_range_succ_iff.mp ht), pow_succ']; split_ifs <;> rfl
  rw [h, neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · rw [if_pos ((st n 0).2 (by omega)), e]; push_cast; ring
  · rw [if_neg fun h => by have := (st n 0).1 h; omega, e]; push_cast; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a266592.main := by
  have K : ∀ n, 990 * (a (n + 1) : ℤ) = -45 * (-1) ^ n + 10990 * 10 ^ n - 55 := fun n => by
    induction n with
    | zero => norm_num [show a 1 = 11 by decide]
    | succ n ih => rw [pow_succ, pow_succ]; linarith [astep n]
  have P (n : ℕ) (hn : 3 < n) : (a n : ℤ) = 10 * a (n - 1) + a (n - 2) - 10 * a (n - 3) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have h1 := astep (m + 2); rw [pow_succ, pow_succ] at h1
    show (a (m + 4) : ℤ) = 10 * a (m + 3) + a (m + 2) - 10 * a (m + 1); linarith [astep m]
  refine ⟨fun n hn => by obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; rw [K m]; ring, P, ?_⟩
  rw [show ∀ B : ℤ⟦X⟧, B * ((1 - X) * (1 + X) * (1 - 10 * X)) = B - C 10 * (B * X ^ 1) - B * X ^ 2 + C 10 * (B * X ^ 3) from
    fun _ => by simp only [map_ofNat]; ring]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_one, coeff_X, coeff_mk]
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n <;> decide +kernel
  · split_ifs <;> first | omega | linarith [P n h]
