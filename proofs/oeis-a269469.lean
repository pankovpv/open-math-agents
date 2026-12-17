import OMAStatements.S_oeis_a269469
open Finset OMA.S_oeis_a269469 PowerSeries

private lemma gi {α : Type*} [DecidableEq α] (a b c d e : α) :
    (if (a = b ∧ b = c) ∨ (b = c ∧ c = d) ∨ (c = d ∧ d = e) ∨ (a = b ∧ a = d ∧ d = e) then (0 : ℤ) else 1) =
    1 - (if b = a ∧ c = a then 1 else 0) - (if c = b ∧ d = b then 1 else 0)
      - (if d = c ∧ e = c then 1 else 0) - (if b = a ∧ d = a ∧ e = a then 1 else 0)
      + (if b = a ∧ c = a ∧ d = a then 1 else 0) + (if c = b ∧ d = b ∧ e = b then 1 else 0)
      + (if b = a ∧ c = a ∧ d = a ∧ e = a then 1 else 0) := by grind

private lemma te (j : ℕ) : terms j = (j : ℤ) ^ 5 + 5 * j ^ 4 + 7 * j ^ 3 + 2 * j ^ 2 - j := by
  cases j with
  | zero => rfl
  | succ k =>
    classical
    have hc : (count (k + 1) : ℤ) = ((k + 1 : ℤ) + 1) ^ 5 - 3 * (k + 1 + 1) ^ 3 + (k + 1 + 1) ^ 2 + (k + 1 + 1) := by
      rw [count, Finset.card_filter]; push_cast; simp only [Fintype.sum_prod_type]
      have h : ∀ a b c d e : Fin (k + 2), (if ¬bad (a, b, c, d, e) then (1 : ℤ) else 0) =
          if (a = b ∧ b = c) ∨ (b = c ∧ c = d) ∨ (c = d ∧ d = e) ∨ (a = b ∧ a = d ∧ d = e) then 0 else 1 :=
        fun a b c d e => by by_cases h : bad (a, b, c, d, e) <;> simp_all [bad]
      simp_rw [h, gi]; simp only [sum_sub_distrib, sum_add_distrib]
      simp [ite_and, Finset.sum_ite_irrel]; ring
    rw [terms, hc]; push_cast; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a269469.main := by
  refine ⟨fun n => by simp only [te]; push_cast; ring, fun n => by simp only [te]; push_cast; ring, ?_⟩
  rw [show ((1 - X) ^ 6 : PowerSeries ℤ) = 1 - C 6 * X ^ 1 + C 15 * X ^ 2 - C 20 * X ^ 3 +
        C 15 * X ^ 4 - C 6 * X ^ 5 + X ^ 6 by simp only [map_ofNat, pow_one]; ring,
      show (2 * X * (7 + 45 * X + 9 * X ^ 2 - X ^ 3) : PowerSeries ℤ) =
        C 14 * X ^ 1 + C 90 * X ^ 2 + C 18 * X ^ 3 - C 2 * X ^ 4 by simp only [map_ofNat, pow_one]; ring]
  ext k
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, coeff_C_mul,
    coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  rcases Nat.lt_or_ge k 6 with hk | hk
  · interval_cases k <;> norm_num [te]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
    simp (disch := omega) [te, Nat.add_sub_assoc]; ring
