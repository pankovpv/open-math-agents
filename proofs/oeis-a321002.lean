import OMAStatements.S_oeis_a321002
import Mathlib

open Finset OMA.S_oeis_a321002

theorem OMA.solution : type_of% @OMA.S_oeis_a321002.main := fun n => by
  have ps (f : ℕ → ℕ) (a : ℕ) : ∀ k, ∑ i ∈ Ico (2 * a) (2 * (a + k)), f i = ∑ j ∈ Ico a (a + k), (f (2 * j) + f (2 * j + 1)) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (a + (k + 1)) = (2 * (a + k) + 1) + 1 by ring, sum_Ico_succ_top (by omega),
        sum_Ico_succ_top (by omega), ih, show a + (k + 1) = (a + k) + 1 by ring, sum_Ico_succ_top (by omega)]; ring
  have bs (f : ℕ → ℕ) (m : ℕ) : ∑ i ∈ Ico (2 ^ (m + 1)) (2 ^ (m + 2)), f i = ∑ j ∈ Ico (2 ^ m) (2 ^ (m + 1)), (f (2 * j) + f (2 * j + 1)) := by
    have := ps f (2 ^ m) (2 ^ m)
    rwa [show 2 * 2 ^ m = 2 ^ (m + 1) by ring, show 2 * (2 ^ m + 2 ^ m) = 2 ^ (m + 2) by ring, show 2 ^ m + 2 ^ m = 2 ^ (m + 1) by ring] at this
  have vs (j b : ℕ) (hj : 1 ≤ j) (hb : b < 2) : A175046 (2 * j + b) = if b = j % 2 then b + 2 * A175046 j else 3 * b + 4 * A175046 j := by
    unfold A175046
    rw [show Nat.digits 2 (2 * j + b) = b :: Nat.digits 2 j by rw [Nat.digits_def' (by norm_num) (by omega), show (2 * j + b) % 2 = b by omega, show (2 * j + b) / 2 = j by omega],
      Nat.digits_def' (by norm_num) (by omega : 0 < j), extRuns]
    split_ifs <;> simp [Nat.ofDigits_cons] <;> ring
  induction n with
  | zero => decide
  | succ n ih =>
    have ts : ∑ i ∈ Ico (2 ^ (n + 1)) (2 ^ (n + 2)), A175046 i =
        6 * ∑ j ∈ Ico (2 ^ n) (2 ^ (n + 1)), A175046 j + ∑ j ∈ Ico (2 ^ n) (2 ^ (n + 1)), (if j % 2 = 0 then 3 else 1) := by
      rw [bs, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hj1 : 1 ≤ j := le_trans Nat.one_le_two_pow (mem_Ico.mp hj).1
      have e0 := vs j 0 hj1 (by norm_num); have e1 := vs j 1 hj1 (by norm_num)
      simp only [add_zero, mul_zero, zero_add] at e0 e1; rw [e0, e1]
      rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h] <;> ring
    rw [show n + 1 + 1 = n + 2 by ring, ts, ← ih]
    rcases n with _ | m
    · decide
    · have psum : ∑ j ∈ Ico (2 ^ (m + 1)) (2 ^ (m + 2)), (if j % 2 = 0 then 3 else 1) = 2 ^ (m + 2) := by
        rw [bs]
        have e (j : ℕ) : (if 2 * j % 2 = 0 then 3 else 1) + (if (2 * j + 1) % 2 = 0 then 3 else 1) = 4 := by rw [if_pos (by omega), if_neg (by omega)]
        simp only [e, sum_const, Nat.card_Ico, smul_eq_mul]
        rw [show 2 ^ (m + 1) - 2 ^ m = 2 ^ m by rw [pow_succ]; omega, show 2 ^ (m + 2) = 2 ^ m * 4 by ring]
      rw [psum]; unfold a
      simp only [show m + 1 + 1 ≠ 0 by omega, show m + 1 ≠ 0 by omega, if_false, show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega]
      have h1 : 2 ^ m ≤ 20 * 6 ^ m := (Nat.pow_le_pow_left (by norm_num : 2 ≤ 6) m).trans (by omega)
      have h2 : 2 ^ (m + 1) ≤ 20 * 6 ^ (m + 1) := (Nat.pow_le_pow_left (by norm_num : 2 ≤ 6) _).trans (by omega)
      zify [h1, h2]; ring
