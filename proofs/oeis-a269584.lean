import OMAStatements.S_oeis_a269584

-- Follows the counting argument formalized by @adanthar.
open OMA.S_oeis_a269584 Finset PowerSeries

private lemma ce (n : ℕ) : count n = (n : ℚ) ^ 4 + 4 * n ^ 3 + 5 * n ^ 2 + 5 * n + 1 := by
  have ind (a b c d : ℕ) : (if allowed (repeats a b c d) then (1 : ℚ) else 0) =
      1 - if b = a ∧ d = c ∧ (a + 2 ≤ c ∨ c + 2 ≤ a) then 1 else 0 := by
    have ai : allowed (repeats a b c d) = true ↔ ¬(b = a ∧ d = c ∧ (a + 2 ≤ c ∨ c + 2 ≤ a)) := by
      unfold repeats
      split_ifs <;> simp only [List.nil_append, List.append_nil, List.cons_append, allowed,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, true_iff] <;> omega
    by_cases h : b = a ∧ d = c ∧ (a + 2 ≤ c ∨ c + 2 ≤ a)
    · rw [if_neg (by rw [ai]; exact not_not.mpr h), if_pos h]; ring
    · rw [if_pos (ai.mpr h), if_neg h]; ring
  have viol : (∑ a ∈ range (n + 1), ∑ c ∈ range (n + 1), if a + 2 ≤ c ∨ c + 2 ≤ a then (1 : ℚ) else 0) = n ^ 2 - n := by
    let f (a c : ℕ) : ℚ := if a + 2 ≤ c ∨ c + 2 ≤ a then 1 else 0
    change (∑ a ∈ range (n + 1), ∑ c ∈ range (n + 1), f a c) = _
    induction n with
    | zero => norm_num [sum_range_succ, f]
    | succ n ih =>
      rw [sum_range_succ]; simp_rw [sum_range_succ (f _) (n + 1), sum_add_distrib]
      have border : (∑ a ∈ range (n + 1), f a (n + 1)) = n := by
        simp only [f, sum_boole, show (range (n + 1)).filter (fun a => a + 2 ≤ n + 1 ∨ n + 1 + 2 ≤ a) = range n by
          ext; simp only [mem_filter, mem_range]; omega, card_range]
      simp_rw [ih, show ∀ a, f (n + 1) a = f a (n + 1) from fun _ => by simp only [f, or_comm],
        border, show f (n + 1) (n + 1) = 0 by simp [f], Nat.cast_succ]; ring
  unfold count
  simp only [ind, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
  have h : (∑ a ∈ range (n + 1), ∑ c ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ d ∈ range (n + 1),
      if b = a ∧ d = c ∧ (a + 2 ≤ c ∨ c + 2 ≤ a) then (1 : ℚ) else 0) = n ^ 2 - n := by
    rw [← viol]
    refine sum_congr rfl fun a ha => sum_congr rfl fun c hc => ?_
    rw [sum_eq_single_of_mem a ha fun _ _ h => by simp [h], sum_eq_single_of_mem c hc fun _ _ h => by simp [h]]; simp
  rw [h]; push_cast; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a269584.main := by
  refine ⟨ce, fun n => by simp [terms, ce]; ring, ?_⟩
  have cn (k a : ℕ) [Nat.AtLeastTwo a] (f : PowerSeries ℚ) : coeff k (f * ofNat(a)) = coeff k f * ofNat(a) := coeff_mul_C _ _ _
  ring_nf; ext k
  simp only [map_neg, map_add, map_sub, cn, coeff_X_pow_mul', coeff_mk, coeff_X_pow, coeff_X]
  rcases lt_or_ge k 6 with hk | hk
  · interval_cases k <;> norm_num [terms, ce]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp (disch := omega) [Nat.add_sub_assoc, terms, ce]; ring
