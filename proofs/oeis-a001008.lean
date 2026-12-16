import OMAStatements.S_oeis_a001008

open Polynomial Finset OMA.S_oeis_a001008

private noncomputable def sl (a : ℚ) : ℕ → ℚ[X]
  | 0 => 0
  | n + 1 => let c := C (a / ((n : ℚ) + 1)); sl a n * (1 + c * X) + c

private lemma sl_deg (a : ℚ) (n : ℕ) : (sl a (n + 1)).natDegree ≤ n := by
  induction n with
  | zero => simp [sl]
  | succ n ih => rw [sl, natDegree_add_C]; exact natDegree_mul_le.trans (add_le_add ih (by compute_degree))

private lemma sl_zero (a : ℚ) (n : ℕ) : (sl a n).eval 0 = a * H n := by
  induction n with
  | zero => simp [sl, H]
  | succ n ih => simp [sl, ih, H, sum_range_succ, mul_add, div_eq_mul_inv]

private lemma ch_eval (a x : ℚ) (n : ℕ) : Ring.choose ((n : ℚ) + a * x) n = 1 + x * (sl a n).eval x := by
  induction n with
  | zero => simp [sl]
  | succ n ih =>
    have h := Ring.choose_smul_choose (((n : ℚ) + a * x) + 1) (n := n + 1) (k := 1) (by omega)
    simp [nsmul_eq_mul, ih] at h
    rw [Nat.cast_succ, add_right_comm (n : ℚ) 1 (a * x)]
    simp only [sl, eval_add, eval_mul, eval_C, eval_one, eval_X]; field_simp; linear_combination h

theorem OMA.solution : type_of% @OMA.S_oeis_a001008.main := by
  intro m hm n
  cases n with
  | zero => simp [H]
  | succ n =>
    let a : ℚ := (m : ℚ) - 1
    let P : ℚ[X] := sl a (n + 1) - sl (-1) (n + 1)
    have hP : P.natDegree < n + 1 := Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans (max_le (sl_deg a n) (sl_deg (-1) n)))
    have hz := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hP) (0 : ℚ)
    rw [fwdDiff_iter_eq_sum_shift] at hz
    have h0 : ∑ k ∈ range (n + 2), (-1 : ℚ) ^ k * (n + 1).choose k * P.eval (k : ℚ) = 0 := by
      refine (neg_one_pow_mul_eq_zero_iff (n := n + 1)).mp ?_
      rw [mul_sum]; convert hz using 1 <;> try rfl
      refine sum_congr rfl fun k hk => ?_
      have hkn := mem_range.mp hk
      have sg : (-1 : ℚ) ^ (n + 1 + k) = (-1) ^ (n + 1 - k) := by
        rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n + 1 - k)]; congr 1; omega
      simp [zsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, ← pow_add, sg]
    rw [Nat.range_succ_eq_Icc_zero, ← insert_Icc_add_one_left_eq_Icc (Nat.zero_le _), sum_insert (by simp)] at h0
    have hd : ∑ k ∈ Icc 1 (n + 1), (-1 : ℚ) ^ (k + 1) * (n + 1).choose k * P.eval (k : ℚ) = P.eval 0 := by
      simpa [pow_succ, neg_mul, ← sum_neg_distrib] using (eq_neg_of_add_eq_zero_left h0).symm
    have hP0 : P.eval 0 = (m : ℚ) * H (n + 1) := by simp [P, sl_zero, a]; ring
    rw [hP0] at hd
    rw [one_div, ← div_eq_inv_mul, eq_div_iff (by exact_mod_cast hm), mul_comm, ← hd]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨hk0, hkn⟩ := mem_Icc.mp hk
    have hnd : ((n + 1).choose k : ℚ) * P.eval (k : ℚ) * k =
        Ring.choose ((m * k : ℤ) : ℚ) k * Ring.choose ((↑(n + 1) + (m - 1) * k : ℤ) : ℚ) (n + 1 - k) := by
      have rt := ch_eval (-1) (k : ℚ) (n + 1)
      rw [neg_one_mul, ← sub_eq_add_neg, ← Nat.cast_sub hkn, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)] at rt
      have h := Ring.choose_smul_choose ((↑(n + 1) : ℚ) + ((m : ℚ) - 1) * k) (k := n + 1 - k) (n := n + 1) (Nat.sub_le _ _)
      rw [nsmul_eq_mul, Nat.choose_symm hkn, Nat.sub_sub_self hkn, Nat.cast_sub hkn,
        show (↑(n + 1) : ℚ) + ((m : ℚ) - 1) * k - ((↑(n + 1) : ℚ) - k) = m * (k : ℚ) by ring, ch_eval] at h
      push_cast at h ⊢; rw [mul_comm (Ring.choose _ k), ← h]; simp only [P, a, eval_sub]
      linear_combination ((n + 1).choose k : ℚ) * rt
    rw [mul_assoc (((-1 : ℚ) ^ (k + 1)) / k), ← hnd]; field_simp
