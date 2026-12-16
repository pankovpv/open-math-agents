import OMAStatements.S_oeis_a110711
-- Credit: @vavo. Combine two instances of the Franel recurrence directly.

open OMA.S_oeis_a110711 Finset

private lemma ch_down (N k : ℕ) : (Nat.choose N k : ℚ) = Nat.choose (N + 1) k * (((N : ℚ) + 1) - k) / ((N : ℚ) + 1) := by
  rw [eq_div_iff (by positivity)]
  rcases Nat.lt_or_ge (N + 1) k with h | h
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
  · simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h] using congrArg ((↑) : ℕ → ℚ) (Nat.choose_mul_succ_eq N k)

private lemma ch_next (N k : ℕ) : (Nat.choose N (k + 1) : ℚ) = ((N : ℚ) - k) * Nat.choose N k / ((k : ℚ) + 1) := by
  rw [eq_div_iff (by positivity)]
  rcases Nat.lt_or_ge N k with h | h
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
  · simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h, mul_comm] using congrArg ((↑) : ℕ → ℚ) (Nat.choose_succ_right_eq N k)

private noncomputable def GF (m k : ℕ) : ℚ :=
  -((k : ℚ) ^ 3 * (4 * k ^ 3 - 18 * k ^ 2 * m - 30 * k ^ 2 + 27 * k * m ^ 2 + 93 * k * m + 78 * k
    - 14 * m ^ 3 - 74 * m ^ 2 - 128 * m - 72) * (Nat.choose (m + 2) k : ℚ) ^ 3) / (((m : ℚ) + 1) * ((m : ℚ) + 2) ^ 3)

private lemma franel_rec (m : ℕ) :
    8 * ((m : ℚ) + 1) ^ 2 * franel m + (7 * (m : ℚ) ^ 2 + 21 * m + 16) * franel (m + 1)
      - ((m : ℚ) + 2) ^ 2 * franel (m + 2) = 0 := by
  have h (n : ℕ) (hn : n ≤ m + 2) : (franel n : ℚ) = ∑ k ∈ range (m + 3), (Nat.choose n k : ℚ) ^ 3 := by
    simp only [franel, Nat.cast_sum, Nat.cast_pow]
    exact sum_subset (range_subset_range.mpr (by omega)) fun k _ hk => by
      simp [Nat.choose_eq_zero_of_lt (show n < k by simp at hk; omega)]
  rw [h m (by omega), h (m + 1) (by omega), h (m + 2) le_rfl, mul_sum, mul_sum, mul_sum,
    ← sum_add_distrib, ← sum_sub_distrib]
  have ht (k : ℕ) : 8 * ((m : ℚ) + 1) ^ 2 * (Nat.choose m k : ℚ) ^ 3
      + (7 * (m : ℚ) ^ 2 + 21 * m + 16) * (Nat.choose (m + 1) k : ℚ) ^ 3
      - ((m : ℚ) + 2) ^ 2 * (Nat.choose (m + 2) k : ℚ) ^ 3 = GF m (k + 1) - GF m k := by
    unfold GF; rw [ch_down m k, ch_down (m + 1) k, ch_next (m + 2) k]; push_cast; field_simp (disch := positivity); ring
  rw [sum_congr rfl fun k _ => ht k, sum_range_sub (GF m)]; simp [GF]

theorem OMA.solution : type_of% @OMA.S_oeis_a110711.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have r0 := franel_rec m; have r1 := franel_rec (m + 1)
  simp only [a, Nat.reduceSubDiff, add_tsub_cancel_right]
  push_cast at r1 ⊢
  linear_combination (norm := (field_simp (disch := positivity); ring))
    (((m : ℚ) - 2) / ((m : ℚ) + 2)) * r0 + (((m : ℚ) + 1) / ((m : ℚ) + 3)) * r1
