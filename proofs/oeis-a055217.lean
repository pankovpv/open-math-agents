import OMAStatements.S_oeis_a055217

open OMA.S_oeis_a055217 Polynomial Finset

private noncomputable def P : ℤ[X] := 1 + X + X ^ 2
private noncomputable def T (m k : ℕ) : ℤ := (P ^ m).coeff k

theorem OMA.solution : type_of% @OMA.S_oeis_a055217.main := by
  have pas (m k : ℕ) : T (m + 1) (k + 2) = T m (k + 2) + T m (k + 1) + T m k := by
    unfold T; rw [pow_succ', P]; simp only [add_mul, one_mul, coeff_add, coeff_X_mul, coeff_X_pow_mul]
  have Rr (m k : ℕ) : ((k : ℤ) + 3) * T m (k + 3) + ((k : ℤ) + 2) * T m (k + 2) + ((k : ℤ) + 1) * T m (k + 1) =
      (m : ℤ) * (T m (k + 2) + 2 * T m (k + 1)) := by
    have hd : P * derivative (P ^ m) = (m : ℤ[X]) * (derivative P * P ^ m) := by
      rcases m with _ | m
      · simp
      · rw [derivative_pow, Nat.add_sub_cancel, ← C_eq_natCast]; ring
    have h := congrArg (fun q => q.coeff (k + 2)) hd
    rw [show derivative P = 1 + 2 * X by simp [P], ← C_eq_natCast, coeff_C_mul] at h
    have e1 (q : ℤ[X]) : (P * q).coeff (k + 2) = q.coeff (k + 2) + q.coeff (k + 1) + q.coeff k := by
      rw [P]; simp only [add_mul, one_mul, coeff_add, coeff_X_mul, coeff_X_pow_mul]
    have e2 (q : ℤ[X]) : ((1 + 2 * X) * q).coeff (k + 2) = q.coeff (k + 2) + 2 * q.coeff (k + 1) := by
      simp only [add_mul, one_mul, coeff_add, mul_assoc]; rw [show (2 : ℤ[X]) = C 2 by simp, coeff_C_mul, coeff_X_mul]
    rw [e1, e2] at h; simp only [coeff_derivative] at h; unfold T; push_cast at h; linear_combination h
  have degP (n : ℕ) : (P ^ n).natDegree ≤ 2 * n := by
    have : P.natDegree ≤ 2 := by unfold P; compute_degree
    exact natDegree_pow_le.trans (by nlinarith)
  have reflP (n : ℕ) : reflect (2 * n) (P ^ n) = P ^ n := by
    have hr : reflect 2 P = P := by
      ext i; rw [coeff_reflect]
      by_cases hi : i ≤ 2
      · rw [revAt_le hi]; interval_cases i <;> simp [P, coeff_X, coeff_one]
      · rw [revAt_eq_self_of_lt (by omega)]
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, show 2 * (n + 1) = 2 * n + 2 by ring, reflect_mul _ _ (degP n) (by unfold P; compute_degree), ih, hr]
  have bT (n : ℕ) : 2 * b n = 3 ^ (n + 1) - T (n + 1) (n + 1) := by
    have tot : ∑ k ∈ range (2 * (n + 1) + 1), T (n + 1) k = 3 ^ (n + 1) := by
      have h := eval_eq_sum_range' (p := P ^ (n + 1)) (n := 2 * (n + 1) + 1) (by have := degP (n + 1); omega) 1
      simp only [one_pow, mul_one] at h; unfold T; rw [← h]; simp [P]
    rw [show 2 * (n + 1) + 1 = (n + 2) + (n + 1) by ring, sum_range_add, sum_range_succ] at tot
    have h2 : ∑ x ∈ range (n + 1), T (n + 1) (n + 2 + x) = ∑ x ∈ range (n + 1), T (n + 1) x := by
      rw [← sum_range_reflect (fun x => T (n + 1) x) (n + 1)]
      refine sum_congr rfl fun x hx => ?_
      simp at hx; unfold T; conv_lhs => rw [← reflP (n + 1)]
      rw [coeff_reflect, revAt_le (by omega : n + 2 + x ≤ 2 * (n + 1))]; congr 1; omega
    rw [h2] at tot; unfold b a; simp only [T, P] at tot ⊢; linear_combination tot
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
  simp only [Nat.reduceSubDiff]
  have b0 := bT N; have b1 := bT (N + 1); have b2 := bT (N + 2); have b3 := bT (N + 3)
  have h0 := Rr (N + 1) N; have h1 := Rr (N + 1) (N + 1); have h2 := Rr (N + 2) N
  have h3 := Rr (N + 2) (N + 1); have h4 := Rr (N + 3) (N + 1)
  have h5 := pas (N + 1) (N + 1); have h6 := pas (N + 1) (N + 2); have h7 := pas (N + 2) (N + 1)
  have h8 := pas (N + 2) (N + 2); have h9 := pas (N + 3) (N + 2)
  refine (mul_eq_zero.mp (?_ : (2 : ℤ) * _ = 0)).resolve_left (by norm_num)
  push_cast at *; ring_nf at *
  linear_combination ((N : ℤ) + 4) * b3 - (5 * (N : ℤ) + 16) * b2 + 3 * ((N : ℤ) + 2) * b1 + 9 * ((N : ℤ) + 2) * b0 -
    ((-3) * h0 + 3 * h1 + 4 * h2 - h3 - h4 + (-6 * (N : ℤ) - 15) * h5 + (3 * (N : ℤ) + 12) * h6 +
      (-4 * (N : ℤ) - 12) * h7 + (2 * (N : ℤ) + 8) * h8 + ((N : ℤ) + 4) * h9)
