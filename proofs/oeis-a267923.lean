import OMAStatements.S_oeis_a267923

open OMA.S_oeis_a267923 PowerSeries

private lemma a012 : a 0 = 1 ∧ a 1 = 11 ∧ a 2 = 11011 := by decide

theorem OMA.solution : type_of% @OMA.S_oeis_a267923.main := by
  have r245 : ∀ l c x, rule 245 l c x = (l || !x) := by decide
  have pat : ∀ n, 1 ≤ n → ∀ i : ℤ, row 245 n i = true ↔ i ≠ (n : ℤ) - 2 := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => intro i; simp only [row, r245, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        decide_eq_true_eq, decide_eq_false_iff_not]; push_cast; omega
    | succ n hn ih =>
      intro i; have := ih (i - 1); have := ih (i + 1); simp only [row, r245]
      rcases hb1 : row 245 n (i - 1) <;> rcases hb2 : row 245 n (i + 1) <;> simp_all <;> omega
  have na : ∀ n, 1 ≤ n → 9 * (a n : ℤ) = 10 * 100 ^ n - 901 := fun n hn => by
    have hs : ∀ k ∈ Finset.range (2 * n + 1),
        ((if row 245 n ((n : ℤ) - k) then 10 ^ k else 0 : ℕ) : ℤ) = (10 : ℤ) ^ k - if k = 2 then 100 else 0 := fun k _ => by
      by_cases hk : k = 2
      · subst hk
        have : row 245 n ((n : ℤ) - (2 : ℕ)) = false := by
          rcases h : row 245 n ((n : ℤ) - (2 : ℕ)) with _ | _
          · rfl
          · have := (pat n hn _).1 h; push_cast at this; omega
        rw [this]; simp
      · rw [(pat n hn _).2 (by omega)]; simp [hk]
    have h9 : ∀ m : ℕ, 9 * ∑ k ∈ Finset.range m, (10 : ℤ) ^ k = 10 ^ m - 1 := fun m => by
      induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    rw [a, Nat.cast_sum, Finset.sum_congr rfl hs, Finset.sum_sub_distrib,
      Finset.sum_ite_eq' (Finset.range (2 * n + 1)) 2, if_pos (by simp; omega), mul_sub, h9, pow_succ, pow_mul]
    norm_num; ring
  have hrec : ∀ n, 2 < n → (a n : ℤ) = 101 * a (n - 1) - 100 * a (n - 2) := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
    have h0 := na (m + 3) (by omega); have h1 := na (m + 2) (by omega); have h2 := na (m + 1) (by omega)
    simp only [pow_succ] at h0 h1 h2; linarith
  refine ⟨hrec, ?_⟩
  rw [show ((1 - X) * (1 - 100 * X) : ℤ⟦X⟧) = 1 - C 101 * X ^ 1 + C 100 * X ^ 2 by simp only [map_ofNat, pow_one]; ring,
    show (1 - 90 * X + 10000 * X ^ 2 : ℤ⟦X⟧) = C 1 - C 90 * X ^ 1 + C 10000 * X ^ 2 by simp only [map_ofNat, map_one, pow_one]]
  ext n
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, mul_comm (C _), ← mul_assoc,
    coeff_mul_X_pow', coeff_mul_C, coeff_mk, coeff_C_mul, coeff_X_pow, coeff_C]
  rcases n with _ | _ | _ | m
  · simp [a012.1]
  · simp [a012.1, a012.2.1]
  · simp [a012.1, a012.2.1, a012.2.2]
  · have := hrec (m + 3) (by omega)
    rw [if_pos (by omega : 1 ≤ m + 3), if_pos (by omega : 2 ≤ m + 3),
      show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega] at *
    rw [if_neg (by omega : m + 3 ≠ 0), if_neg (by omega : m + 3 ≠ 1), if_neg (by omega : m + 3 ≠ 2)]
    linarith
