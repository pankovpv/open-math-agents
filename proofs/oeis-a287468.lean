import OMAStatements.S_oeis_a287468

open OMA.S_oeis_a287468 PowerSeries

private def D (t : ℕ) (x y : ℤ) : Prop :=
  x + y ≤ t ∧ x - y ≤ t ∧ -x + y ≤ t ∧ -x - y ≤ t ∧ (x + y + t) % 2 = 0
private instance (t : ℕ) (x y : ℤ) : Decidable (D t x y) := by unfold D; infer_instance

private lemma diag (n k : ℕ) : state n (k : ℤ) (k : ℤ) = decide (n % 2 = 0 ∧ 2 * k ≤ n) := by
  have tb (j : ℕ) : Nat.testBit 276 j = decide (j = 2 ∨ j = 4 ∨ j = 8) := by
    rcases Nat.lt_or_ge j 10 with h | h
    · interval_cases j <;> decide
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by norm_num : 276 < 2 ^ 10) (Nat.pow_le_pow_right (by norm_num) h))]; simp; omega
  have sp : ∀ t x y, state t x y = decide (D t x y) := fun t => by
    induction t with
    | zero => intro x y; apply Bool.decide_congr; unfold D; push_cast; omega
    | succ t ih =>
      intro x y; show Nat.testBit 276 _ = _; rw [tb, ih, ih, ih, ih, ih]
      apply Bool.decide_congr; simp only [Bool.toNat, decide_eq_true_eq, cond_eq_if]
      by_cases h1 : D t x y <;> by_cases h2 : D t (x - 1) y <;> by_cases h3 : D t (x + 1) y <;>
        by_cases h4 : D t x (y - 1) <;> by_cases h5 : D t x (y + 1) <;>
        simp [h1, h2, h3, h4, h5] <;> simp only [D] at * <;> push_cast at * <;> omega
  rw [sp]; apply Bool.decide_congr; unfold D; omega

private lemma a_odd (n : ℕ) (h : n % 2 = 1) : a n = 0 :=
  Finset.sum_eq_zero fun k _ => by rw [diag]; simp; omega

private lemma a_even (n : ℕ) (h : n % 2 = 0) : 9 * (a n : ℤ) = 10 ^ (n / 2 + 1) - 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, n = 2 * s := ⟨n / 2, by omega⟩
  have hsplit : a (2 * s) = ∑ k ∈ Finset.range (s + 1), 10 ^ k := by
    unfold a; rw [show 2 * s + 1 = s + 1 + s by omega, Finset.sum_range_add]
    have h0 : ∑ x ∈ Finset.range s, (if state (2 * s) (((s + 1 + x : ℕ) : ℤ)) (((s + 1 + x : ℕ) : ℤ)) then 10 ^ (s + 1 + x) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [diag]; simp; omega
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun k hk => by rw [Finset.mem_range] at hk; rw [diag]; simp; omega
  rw [hsplit, show 2 * s / 2 = s by omega]; push_cast
  have := geom_sum_mul (10 : ℤ) (s + 1); linarith

private lemma hrec (n : ℕ) (hn : 3 < n) : (a n : ℤ) = 11 * a (n - 2) - 10 * a (n - 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  rw [show k + 4 - 2 = k + 2 by omega, show k + 4 - 4 = k by omega]
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have c4 := a_even (k + 4) (by omega); have c2 := a_even (k + 2) (by omega); have c0 := a_even k hk
    rw [show (k + 4) / 2 = k / 2 + 2 by omega] at c4; rw [show (k + 2) / 2 = k / 2 + 1 by omega] at c2
    simp only [pow_add] at c4 c2 c0; omega
  · rw [a_odd (k + 4) (by omega), a_odd (k + 2) (by omega), a_odd k hk]; norm_num

theorem OMA.solution : type_of% @OMA.S_oeis_a287468.main := by
  refine ⟨?_, a_even, a_odd, hrec⟩
  set A : ℤ⟦X⟧ := mk (fun n => (a n : ℤ)) with hA
  rw [show A * ((1 - X) * (1 + X) * (1 - 10 * X ^ 2)) = A - C 11 * (A * X ^ 2) + C 10 * (A * X ^ 4) by
    rw [map_ofNat C 11, map_ofNat C 10]; ring]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', hA, coeff_mk, coeff_one]
  have v0 : a 0 = 1 := by have := a_even 0 rfl; norm_num at this; omega
  have v2 : a 2 = 11 := by have := a_even 2 rfl; norm_num at this; omega
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n
    · omega
    · simp [a_odd 1 rfl]
    · simp [v0, v2]
    · simp [a_odd 1 rfl, a_odd 3 rfl]
  · have r := hrec n (by omega)
    simp (disch := omega) [if_pos, if_neg]
    linear_combination r
