import OMAStatements.S_oeis_a125343
open OMA.S_oeis_a125343 PowerSeries

private def A : Matrix (Fin 6) (Fin 6) ℕ := .of fun x y => if adjOk x y then 1 else 0

private abbrev K {n} (x : Fin 6) (w : Fin n → Fin 6) : Fin (n + 1) → Fin 6 := Fin.cons x w

private lemma pw (n : ℕ) (x y : Fin 6) : (A ^ n) x y = ∑ w : Fin n → Fin 6,
    if K x w (Fin.last n) = y then ∏ i, A (K x w i.castSucc) (w i) else 0 := by
  induction n generalizing x with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, ← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
    simp [ih, Finset.mul_sum, Fin.prod_univ_succ, ← Fin.succ_last, mul_ite]

private lemma tr (n : ℕ) : a (n + 1) = (A ^ (n + 1)).trace := by
  simp only [Matrix.trace, Matrix.diag, pw, ← Fin.succ_last, Fin.cons_succ]
  rw [Finset.sum_comm]; simp [A, Finset.prod_boole, a]; congr! 3
  rw [isValid, Fin.forall_fin_succ']; simp [Fin.forall_fin_succ, Nat.mod_eq_of_lt, and_comm]
  exact fun _ => .rfl

private lemma R (n : ℕ) (h : 4 ≤ n) : a n + a (n - 2) + 4 * a (n - 3) = 6 * a (n - 1) := by
  have E : A ^ 4 + A ^ 2 + 4 • A = 6 • A ^ 3 := by decide
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have := congrArg (fun M => (A ^ k * M).trace) E
  simp only [mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, ← pow_add, ← pow_succ] at this
  simpa [tr] using this

theorem OMA.solution : type_of% @OMA.S_oeis_a125343.main := by
  have v : a 0 = 1 ∧ a 1 = 6 ∧ a 2 = 34 ∧ a 3 = 186 := by decide +kernel
  refine ⟨?_, fun n hn => ?_, fun n hn => by have := R n hn; zify at this; linarith⟩
  · ext n
    rw [show ((1 - X) * (1 - 5 * X - 4 * X ^ 2) : ℚ⟦X⟧) = 1 - X ^ 1 * C 6 + X ^ 2 + X ^ 3 * C 4 by
          simp only [map_ofNat]; ring,
        show (1 - X ^ 2 - 8 * X ^ 3 : ℚ⟦X⟧) = 1 - X ^ 2 - X ^ 3 * C 8 by simp only [map_ofNat]; ring]
    simp only [mul_add, mul_sub, ← mul_assoc, map_add, map_sub, coeff_mul_C, coeff_mul_X_pow',
      mul_one, coeff_mk, coeff_X_pow, coeff_one]
    rcases lt_or_ge n 4 with h | h
    · interval_cases n <;> norm_num [v]
    · have := congrArg (Nat.cast (R := ℚ)) (R n h); push_cast at this
      simp (disch := omega) only [if_pos, if_neg]; linarith
  · have s := Real.sq_sqrt (show (0 : ℝ) ≤ 41 by norm_num)
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases h : n < 4
      · interval_cases n <;> simp [v] <;> linarith
      · have := congrArg (Nat.cast (R := ℝ)) (R n (by omega)); push_cast at this
        rw [ih (n - 1) (by omega) (by omega), ih (n - 2) (by omega) (by omega),
          ih (n - 3) (by omega) (by omega)] at this
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
        simp at this
        let x := (5 - √41) / 2; let y := (5 + √41) / 2
        have hx : x ^ 2 = 5 * x + 4 := by dsimp [x]; linear_combination s / 4
        have hy : y ^ 2 = 5 * y + 4 := by dsimp [y]; linear_combination s / 4
        change (a (k + 4) : ℝ) = _
        linear_combination this - x ^ (k + 1) * (x - 1) * hx - y ^ (k + 1) * (y - 1) * hy
