import OMAStatements.S_oeis_a348175
import Mathlib

-- Credit: @ivillar.

open OMA.S_oeis_a348175

private def rv : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, k => rv n (k / 2) + (k % 2) * 2 ^ n

theorem OMA.solution : type_of% @OMA.S_oeis_a348175.main := by
  have rv_lt n : ∀ k, rv n k < 2 ^ n := by
    induction n with
    | zero => intro k; simp [rv]
    | succ n ih =>
      intro k; have := ih (k / 2); have : k % 2 * 2 ^ n ≤ 2 ^ n := by simpa using Nat.mul_le_mul_right (2 ^ n) (show k % 2 ≤ 1 by omega)
      show rv n (k / 2) + k % 2 * 2 ^ n < 2 ^ (n + 1); rw [pow_succ]; omega
  have dstep n k : Nat.digits 2 (2 ^ (n + 1) + k) = k % 2 :: Nat.digits 2 (2 ^ n + k / 2) := by
    have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
    rw [Nat.digits_def' (by norm_num) (by positivity)]; congr 1 <;> [omega; (congr 1; omega)]
  have hA03 n : ∀ j, j < 2 ^ n → A030109 (2 ^ n + j) = rv n j := by
    have hrev n : ∀ j, j < 2 ^ n → Nat.ofDigits 2 (Nat.digits 2 (2 ^ n + j)).reverse = 2 * rv n j + 1 := by
      induction n with
      | zero =>
        intro j hj; obtain rfl : j = 0 := by simp at hj; omega
        rw [show 2 ^ 0 + 0 = 1 by norm_num, Nat.digits_def' (by norm_num) (by norm_num)]; simp [rv, Nat.ofDigits]
      | succ n ih =>
        intro j hj; have hj2 : j / 2 < 2 ^ n := by rw [pow_succ] at hj; omega
        have dlen : (Nat.digits 2 (2 ^ n + j / 2)).length = n + 1 := by
          rw [Nat.digits_len 2 _ (by norm_num) (by positivity)]; congr 1
          exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
        rw [dstep, List.reverse_cons, Nat.ofDigits_append, ih (j / 2) hj2, List.length_reverse, dlen]
        simp only [rv, Nat.ofDigits, Nat.cast_id, mul_zero, add_zero]; rw [pow_succ]; ring
    intro j hj; rw [A030109, hrev n j hj]; omega
  have hA0 : A119733 0 = 0 := by rw [A119733, dif_pos rfl]
  have hAtop n : ∀ m, m < 2 ^ n → A119733 (2 ^ n + m) = 2 ^ n + 3 * A119733 m := by
    have wstep k : (Nat.digits 2 k).sum = k % 2 + (Nat.digits 2 (k / 2)).sum := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · rw [Nat.digits_def' (by norm_num) hk, List.sum_cons]
    have wtop n : ∀ j, j < 2 ^ n → (Nat.digits 2 (2 ^ n + j)).sum = (Nat.digits 2 j).sum + 1 := by
      induction n with
      | zero =>
        intro j hj; obtain rfl : j = 0 := by simp at hj; omega
        rw [wstep]; norm_num
      | succ n ih =>
        intro j hj; have hj2 : j / 2 < 2 ^ n := by rw [pow_succ] at hj; omega
        rw [dstep, List.sum_cons, ih (j / 2) hj2, wstep j]; omega
    have hAe m : A119733 (2 * m) = 2 * A119733 m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [mul_zero, hA0]
      · rw [A119733, dif_neg (by omega), if_pos (by omega), show 2 * m / 2 = m by omega]
    have hAo m : A119733 (2 * m + 1) = 2 * A119733 m + 3 ^ (Nat.digits 2 m).sum := by
      rw [A119733, dif_neg (by omega), if_neg (by omega), show (2 * m + 1 - 1) / 2 = m by omega]
    induction n with
    | zero =>
      intro m hm; obtain rfl : m = 0 := by simp at hm; omega
      have h1 := hAo 0; simp [hA0] at h1; simp [h1, hA0]
    | succ n ih =>
      intro m hm; rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
      · have hj : j < 2 ^ n := by rw [pow_succ] at hm; omega
        rw [show 2 ^ (n + 1) + 2 * j = 2 * (2 ^ n + j) by rw [pow_succ]; ring, hAe, ih j hj, hAe]; ring
      · have hj : j < 2 ^ n := by rw [pow_succ] at hm; omega
        rw [show 2 ^ (n + 1) + (2 * j + 1) = 2 * (2 ^ n + j) + 1 by rw [pow_succ]; ring, hAo, ih j hj, wtop n j hj, hAo]; ring
  intro n; induction n with
  | zero =>
    intro k hk; obtain rfl : k = 0 := by simp at hk; omega
    rw [hA03 0 0 (by norm_num)]; exact hA0.symm
  | succ n ih =>
    intro k hk; rw [hA03 (n + 1) k hk]
    have hk2 : k / 2 < 2 ^ n := by rw [pow_succ] at hk; omega
    have e := ih (k / 2) hk2; rw [hA03 n (k / 2) hk2] at e
    show (if k % 2 = 0 then T n (k / 2) else 3 * T n ((k - 1) / 2) + 2 ^ n) = A119733 (rv n (k / 2) + k % 2 * 2 ^ n)
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [if_pos h, h, zero_mul, add_zero, e]
    · rw [if_neg (by omega), h, one_mul, show (k - 1) / 2 = k / 2 by omega, e, add_comm (rv n (k / 2)), hAtop n _ (rv_lt n (k / 2))]; ring
