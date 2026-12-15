import OMAStatements.S_oeis_a269012

open OMA.S_oeis_a269012 PowerSeries

private def w (c : Fin 2 → Fin 2) : ℕ := c 0 + (c 1 : ℕ)

private def sc : (n : ℕ) → ℕ → (Fin n → Fin 2 → Fin 2) → ℕ
  | 0, _, _ => 0
  | n + 1, b, x => b * w (x 0) + sc n (w (x 0)) (fun i => x i.succ)

private def cnt : ℕ → ℕ → ℤ → ℤ
  | 0, _, k => if k = 0 then 1 else 0
  | n + 1, b, k => cnt n 0 k + 2 * cnt n 1 (k - b) + cnt n 2 (k - 2 * b)

private lemma cnt_neg : ∀ n b (k : ℤ), k < 0 → cnt n b k = 0
  | 0, _, _, hk => by simp [cnt, ne_of_lt hk]
  | n + 1, b, k, hk => by
    rw [cnt, cnt_neg n 0 k hk, cnt_neg n 1 _ (by omega), cnt_neg n 2 _ (by omega)]; norm_num

private lemma sc_sum : ∀ m b (x : Fin (m + 1) → Fin 2 → Fin 2),
    sc (m + 1) b x = b * w (x 0) + ∑ j : Fin m, w (x j.castSucc) * w (x j.succ)
  | 0, _, _ => by simp [sc]
  | m + 1, b, x => by rw [sc, sc_sum m, Fin.sum_univ_succ]; simp

private lemma cnt_sum : ∀ n b (k : ℤ),
    (∑ x : Fin n → Fin 2 → Fin 2, if (sc n b x : ℤ) = k then (1 : ℤ) else 0) = cnt n b k
  | 0, _, _ => by simp [sc, cnt, eq_comm]
  | n + 1, b, k => by
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 2 → Fin 2)).sum_comp, Fintype.sum_prod_type]
    change (∑ c, ∑ x, if ((b * w c + sc n (w c) x : ℕ) : ℤ) = k then (1 : ℤ) else 0) = _
    simp only [Nat.cast_add, Nat.cast_mul, ← eq_sub_iff_add_eq', cnt_sum n]
    rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    change cnt n 0 (k - b * (0 : ℤ)) + cnt n 1 (k - b * (1 : ℤ)) +
      (cnt n 1 (k - b * (1 : ℤ)) + cnt n 2 (k - b * (2 : ℤ))) = _
    simp [cnt, mul_comm (b : ℤ) 2]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a269012.main := by
  have acnt n : (a n : ℤ) = cnt n 0 1 := by
    cases n with
    | zero => decide
    | succ m =>
      have hbit (u v : Fin 2) : (if (u : ℕ) + (v : ℕ) = 2 then 1 else 0) = (u : ℕ) * (v : ℕ) := by
        fin_cases u <;> fin_cases v <;> decide
      have hps (x : Fin (m + 1) → Fin 2 → Fin 2) : pairsTotallingTwo m (fun i j => x j i) = sc (m + 1) 0 x := by
        simp only [pairsTotallingTwo, Finset.card_filter, Fintype.sum_prod_type,
          Fin.sum_univ_two, hbit, sc_sum, Nat.zero_mul, Nat.zero_add, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by unfold w; ring
      rw [a, Finset.card_filter, Nat.cast_sum, ← cnt_sum,
        ← (Equiv.piComm (fun (_ : Fin (m + 1)) (_ : Fin 2) => Fin 2)).sum_comp]
      refine Finset.sum_congr rfl fun x _ => ?_
      change ((if pairsTotallingTwo m (fun i j => x j i) = 1 then 1 else 0 : ℕ) : ℤ) = _
      rw [hps]; split_ifs <;> simp_all
  have hrec k : (a (k + 5) : ℤ) = 2 * a (k + 4) + 5 * a (k + 3) - 6 * a (k + 2) - 9 * a (k + 1) := by
    simp only [acnt]; norm_num [cnt, cnt_neg]; ring
  have hinit : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 4 ∧ a 3 = 8 ∧ a 4 = 36 := by
    have : (a 0 : ℤ) = 0 ∧ (a 1 : ℤ) = 0 ∧ (a 2 : ℤ) = 4 ∧ (a 3 : ℤ) = 8 ∧ (a 4 : ℤ) = 36 := by
      simp only [acnt]; decide
    exact_mod_cast this
  obtain ⟨h0, h1, h2, h3, h4⟩ := hinit
  refine ⟨fun n hn => by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simpa using hrec k, ?_, ?_⟩
  · let p := PowerSeries.mk (fun n => (a n : ℚ))
    change p * _ = _
    rw [show p * (1 - X - 3 * X ^ 2) ^ 2 =
      p - (p * X ^ 1 + p * X ^ 1) - 5 • (p * X ^ 2) + 6 • (p * X ^ 3) + 9 • (p * X ^ 4) by
        simp only [nsmul_eq_mul]; ring, show (4 : PowerSeries ℚ) * X ^ 2 = 4 • (X ^ 2) by simp]
    ext n
    simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow, p, coeff_mk]
    simp only [nsmul_eq_mul]
    by_cases h : n < 5
    · interval_cases n <;> norm_num [h0, h1, h2, h3, h4]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ n by omega)
      have hr : (a (k + 5) : ℚ) = 2 * a (k + 4) + 5 * a (k + 3) - 6 * a (k + 2) - 9 * a (k + 1) := by
        exact_mod_cast hrec k
      simp [Nat.add_comm 5 k, show k + 5 ≠ 2 by omega]; linarith
  · let rhs (n : ℕ) : ℝ := 4 * (-((1 / 2) * (1 + Real.sqrt 13)) ^ n * (Real.sqrt 13 - 13 * n) +
      ((1 / 2) * (1 - Real.sqrt 13)) ^ n * (Real.sqrt 13 + 13 * n)) / 169
    have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
    have hrr k : rhs (k + 5) = 2 * rhs (k + 4) + 5 * rhs (k + 3) - 6 * rhs (k + 2) - 9 * rhs (k + 1) := by
      simp only [rhs, pow_add, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      generalize ((1 / 2 : ℝ) * (1 + Real.sqrt 13)) ^ k = u
      generalize ((1 / 2 : ℝ) * (1 - Real.sqrt 13)) ^ k = v
      grind +ring
    intro n hn
    change (a n : ℝ) = rhs n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hb : n < 5
      · interval_cases n <;> simp only [rhs, h1, h2, h3, h4] <;> push_cast <;> grind +ring only
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 5 ≤ n by omega)
        have hr : (a (k + 5) : ℝ) = 2 * a (k + 4) + 5 * a (k + 3) - 6 * a (k + 2) - 9 * a (k + 1) := by
          exact_mod_cast hrec k
        rw [hr, hrr, ih _ (by omega) (by omega), ih _ (by omega) (by omega),
          ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
