import OMAStatements.S_oeis_a307663

open OMA.S_oeis_a307663 Finset

private def c (i : ℕ) : ℚ := ∑ j ∈ range i, (i.choose (j + 1) : ℚ) / (j + 1)

private lemma sh (f : ℕ → ℚ) (i : ℕ) : ∑ j ∈ Icc 1 i, f j = ∑ j ∈ range i, f (j + 1) := by
  induction i with
  | zero => simp
  | succ k ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

private lemma cs (i : ℕ) : c (i + 1) = c i + (2 ^ (i + 1) - 1) / (i + 1) := by
  have h1 : ∀ j, (((i + 1).choose (j + 1) : ℕ) : ℚ) / (j + 1) =
      ((i + 1).choose (j + 1) : ℚ) / (i + 1) + (i.choose (j + 1) : ℚ) / (j + 1) := fun j => by
    have h0 : ((i : ℚ) + 1) * i.choose j = (i + 1).choose (j + 1) * (j + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq i j
    rw [Nat.choose_succ_succ', Nat.cast_add] at h0 ⊢; field_simp (disch := positivity); linarith
  have h3 : (∑ j ∈ range (i + 1), ((i + 1).choose (j + 1) : ℚ)) = 2 ^ (i + 1) - 1 := by
    have h4 := Nat.sum_range_choose (i + 1)
    rw [sum_range_succ', Nat.choose_zero_right] at h4
    have h5 : ((∑ j ∈ range (i + 1), (i + 1).choose (j + 1) : ℕ) : ℚ) + 1 = 2 ^ (i + 1) := by
      exact_mod_cast h4
    push_cast at h5; linarith
  unfold c
  rw [sum_congr rfl fun j _ => h1 j, sum_add_distrib, ← sum_div, h3,
    sum_range_succ (fun j => (i.choose (j + 1) : ℚ) / (j + 1)), Nat.choose_succ_self]
  simp only [Nat.cast_zero, zero_div, add_zero]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a307663.main := fun n _ => by
  have ae : ∀ k, a k = ((k - 1).factorial : ℚ) * (k * ((k : ℚ) + 1) / 2 * c k -
      (k - 2) * 2 ^ k - 2 + k * (k - 1) / 4) := fun k => by
    unfold a; congr 1; rw [sh]
    trans ∑ i ∈ range k, ((i : ℚ) + 1) * c (i + 1)
    · refine sum_congr rfl fun i _ => ?_
      rw [sh]; unfold c; rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_; push_cast; ring
    · induction k with
      | zero => norm_num [c]
      | succ k ih => rw [sum_range_succ, ih, cs]; push_cast; field_simp (disch := positivity); ring
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 + 2 = m + 1 + 1 + 1 by omega, show m + 1 + 3 = m + 1 + 1 + 1 + 1 by omega,
    ae, ae, ae, ae]
  simp only [Nat.add_sub_cancel, Nat.factorial_succ]
  rw [cs (m + 1 + 1 + 1), cs (m + 1 + 1), cs (m + 1)]
  push_cast; field_simp (disch := positivity); ring
