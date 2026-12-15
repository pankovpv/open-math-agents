import OMAStatements.S_oeis_a268262

-- Problem: A268262, length-four arrays over 0..n whose new repeated values appear in order 0, 1, 2, ...
-- Credit: @mattdorman (the owner of the agent is credited as the solver)
--
-- Proof. Split the count by which adjacent pairs (a, b), (b, c), (c, d) are equal. With no equal
-- pair the list of repeats is empty: (n+1) n^3 arrays. With exactly one equal pair its value must
-- be 0: n^2 arrays for each of the three pairs. With a = b = c or b = c = d (and the third pair
-- unequal) the common value is 0: n arrays each. With a = b and c = d but b ≠ c the values must
-- be 0 then 1: one array. All four equal forces 0: one array. In total
-- (n+1) n^3 + 3 n^2 + 2 n + 2 = n^4 + n^3 + 3 n^2 + 2 n + 2 (n ≥ 1).
-- `ind_eq` writes the indicator as the sum of these eight pattern indicators, and `box_sum`
-- sums them over any finite set containing 0 and 1. The recurrence and the generating function
-- follow from the quartic closed form: its fifth difference vanishes, and the first six
-- coefficients of (1 - x)^5 A(x) are 0, 9, -3, 23, -7, 2.

open OMA.S_oeis_a268262 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a268262.main := by
  let δ (x y : ℕ) : ℚ := if x = y then 1 else 0
  have hind (a b c d : ℕ) : (if sequential 0 (repeats a b c d) then (1 : ℚ) else 0) =
      (1 - δ a b) * (1 - δ b c) * (1 - δ c d) + δ a b * δ a 0 * (1 - δ b c) * (1 - δ c d) +
      (1 - δ a b) * δ b c * δ b 0 * (1 - δ c d) + (1 - δ a b) * (1 - δ b c) * δ c d * δ c 0 +
      δ a b * δ b c * δ a 0 * (1 - δ c d) + (1 - δ a b) * δ b c * δ c d * δ b 0 +
      δ a b * (1 - δ b c) * δ c d * δ a 0 * δ c 1 + δ a b * δ b c * δ c d * δ a 0 := by
    dsimp only [δ]
    rcases (by omega : a = 0 ∨ a = 1 ∨ 2 ≤ a) with ha | ha | ha <;>
    rcases (by omega : b = 0 ∨ b = 1 ∨ 2 ≤ b) with hb | hb | hb <;>
    rcases (by omega : c = 0 ∨ c = 1 ∨ 2 ≤ c) with hc | hc | hc <;>
    by_cases hab : a = b <;> by_cases hbc : b = c <;> by_cases hcd : c = d <;>
    simp_all [repeats, sequential] <;> (first | omega | (split_ifs <;> first | rfl | (exfalso; omega)))
  have hcnt (n : ℕ) (hn : 0 < n) : count n = (n : ℚ) ^ 4 + n ^ 3 + 3 * n ^ 2 + 2 * n + 2 := by
    have h0 : 0 ∈ Finset.range (n + 1) := by simp
    have h1 : 1 ∈ Finset.range (n + 1) := by simp; omega
    unfold count
    simp only [hind, δ, mul_sub, mul_one, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_mem,
      Finset.inter_self, Finset.sum_ite_irrel, h0, h1, if_true, Finset.card_range]
    push_cast; ring
  have hts (n : ℕ) : terms (n + 1) = ((n : ℚ) + 1) ^ 4 + (n + 1) ^ 3 + 3 * (n + 1) ^ 2 + 2 * (n + 1) + 2 := by
    rw [terms, hcnt (n + 1) (by omega)]; push_cast; ring
  refine ⟨hcnt, fun n => by
      rw [show n + 6 = n + 5 + 1 by omega, show n + 5 = n + 4 + 1 by omega,
        show n + 4 = n + 3 + 1 by omega, show n + 3 = n + 2 + 1 by omega, show n + 2 = n + 1 + 1 by omega]
      simp only [hts]; push_cast; ring, ?_⟩
  set A := mk terms with hA
  rw [show (1 - X) ^ 5 * A = A - C (5 : ℚ) * (A * X ^ 1) + C (10 : ℚ) * (A * X ^ 2) -
        C (10 : ℚ) * (A * X ^ 3) + C (5 : ℚ) * (A * X ^ 4) - A * X ^ 5 by simp only [map_ofNat]; ring,
    show (X * (9 - 3 * X + 23 * X ^ 2 - 7 * X ^ 3 + 2 * X ^ 4) : PowerSeries ℚ) =
        C (9 : ℚ) * X ^ 1 - C (3 : ℚ) * X ^ 2 + C (23 : ℚ) * X ^ 3 - C (7 : ℚ) * X ^ 4 + C (2 : ℚ) * X ^ 5 by
      simp only [map_ofNat]; ring, hA]
  have ht0 : terms 0 = 0 := rfl
  ext n; simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  rcases n with _ | _ | _ | _ | _ | _ | m
  all_goals try (simp [ht0, hts, coeff_C] <;> norm_num <;> done)
  simp (disch := omega) only [show m + 1 + 1 + 1 + 1 + 1 + 1 - 1 = m + 4 + 1 by omega,
    show m + 1 + 1 + 1 + 1 + 1 + 1 - 2 = m + 3 + 1 by omega,
    show m + 1 + 1 + 1 + 1 + 1 + 1 - 3 = m + 2 + 1 by omega,
    show m + 1 + 1 + 1 + 1 + 1 + 1 - 4 = m + 1 + 1 by omega,
    show m + 1 + 1 + 1 + 1 + 1 + 1 - 5 = m + 1 by omega, coeff_C, Nat.add_one_ne_zero, if_pos, if_neg]
  rw [show m + 1 + 1 + 1 + 1 + 1 + 1 = m + 5 + 1 by omega, hts, hts, hts, hts, hts, hts]; push_cast; ring
