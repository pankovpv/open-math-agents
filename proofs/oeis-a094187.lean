import OMAStatements.S_oeis_a094187
import Mathlib

open Finset OMA.S_oeis_a094187

private lemma a_step (n : ℕ) : a (n + 1) = 162 * ((n : ℚ) + 1) * a n - 17 ^ (n + 1) * oddprod n := by
  have istep : (2 * ((n : ℚ) + 1) - 1) * integral (n + 1) - 2 * ((n : ℚ) + 1) * integral n =
      -(9 / 8 : ℚ) * (17 / 81 : ℚ) ^ (n + 1) := by
    have hpad : integral n = ∑ k ∈ range (n + 2), (n.choose k : ℚ) * (-1 : ℚ) ^ k * moment k := by
      rw [sum_range_succ]; simp [integral]
    rw [show integral (n + 1) = ∑ k ∈ range (n + 2), ((n + 1).choose k : ℚ) * (-1 : ℚ) ^ k * moment k from rfl, hpad]
    simp only [mul_sum, ← sum_sub_distrib]
    have h1 : ∀ k ∈ range (n + 2),
        (2 * ((n : ℚ) + 1) - 1) * (((n + 1).choose k : ℚ) * (-1 : ℚ) ^ k * moment k) -
          2 * ((n : ℚ) + 1) * ((n.choose k : ℚ) * (-1 : ℚ) ^ k * moment k) =
        ((n + 1).choose k : ℚ) * (-1 : ℚ) ^ k * (1 - (9 / 8 : ℚ) * (64 / 81 : ℚ) ^ k) := fun k hk => by
      have hc : (n.choose k : ℚ) * ((n : ℚ) + 1) = ((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - k) := by
        have h := congrArg (fun z : ℕ => (z : ℚ)) (Nat.choose_mul_succ_eq n k)
        push_cast [Nat.cast_sub (show k ≤ n + 1 by rw [mem_range] at hk; omega)] at h; exact h
      have hm : (1 - 2 * (k : ℚ)) * moment k = (9 / 8 : ℚ) * (64 / 81 : ℚ) ^ k - 1 := by
        have hne : (1 - 2 * (k : ℚ)) ≠ 0 := fun he => by
          rcases Nat.eq_zero_or_pos k with rfl | hk0; norm_num at he
          have : (1 : ℚ) ≤ k := by exact_mod_cast hk0
          linarith
        rw [moment, mul_div, mul_comm (1 - 2 * (k : ℚ)), mul_div_cancel_right₀ _ hne]
      calc _ = (((2 * ((n : ℚ) + 1) - 1) * ((n + 1).choose k : ℚ)) - 2 * ((n.choose k : ℚ) * ((n : ℚ) + 1))) * (-1 : ℚ) ^ k * moment k := by ring
        _ = ((n + 1).choose k : ℚ) * (-1 : ℚ) ^ k * (-((1 - 2 * (k : ℚ)) * moment k)) := by rw [hc]; ring
        _ = _ := by rw [hm]; ring
    rw [sum_congr rfl h1]
    have hb : ∑ k ∈ range (n + 2), ((n + 1).choose k : ℚ) * (-1 : ℚ) ^ k = 0 := by simpa [mul_comm] using (add_pow (-1 : ℚ) 1 (n + 1)).symm
    have hp : ∑ k ∈ range (n + 2), ((n + 1).choose k : ℚ) * (-(64 / 81 : ℚ)) ^ k = (17 / 81 : ℚ) ^ (n + 1) := by
      have h := (add_pow (-(64 / 81 : ℚ)) 1 (n + 1)).symm; norm_num at h ⊢; simpa [mul_comm] using h
    simp_rw [mul_sub, mul_one]; rw [sum_sub_distrib, hb]
    have hsum : ∑ k ∈ range (n + 2), ((n + 1).choose k : ℚ) * (-1 : ℚ) ^ k * ((9 / 8 : ℚ) * (64 / 81 : ℚ) ^ k) =
        (9 / 8 : ℚ) * (17 / 81 : ℚ) ^ (n + 1) := by
      rw [← hp, mul_sum]; exact sum_congr rfl fun k _ => by rw [show -(64 / 81 : ℚ) = (-1 : ℚ) * (64 / 81 : ℚ) by norm_num, mul_pow]; ring
    rw [hsum]; ring
  have h := congrArg (fun q : ℚ => (8 / 9 : ℚ) * (81 : ℚ) ^ (n + 1) * oddprod n * q) istep
  have hs : (8 / 9 : ℚ) * (81 : ℚ) ^ (n + 1) * oddprod n * (-(9 / 8 : ℚ) * (17 / 81 : ℚ) ^ (n + 1)) = -(17 : ℚ) ^ (n + 1) * oddprod n := by
    calc _ = -((81 : ℚ) ^ (n + 1) * (17 / 81 : ℚ) ^ (n + 1)) * oddprod n := by ring
      _ = _ := by rw [← mul_pow]; norm_num
  rw [hs] at h; unfold a
  rw [show oddprod (n + 1) = oddprod n * (2 * (n : ℚ) + 1) by rw [oddprod, prod_range_succ]; rfl]
  rw [pow_succ (81 : ℚ) n] at h ⊢; linear_combination h

theorem OMA.solution : type_of% @OMA.S_oeis_a094187.main := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  rw [show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega]; push_cast
  have ht : (17 : ℚ) ^ (j + 2) * oddprod (j + 1) = 17 * (2 * (j : ℚ) + 1) * (17 ^ (j + 1) * oddprod j) := by
    rw [show oddprod (j + 1) = oddprod j * (2 * (j : ℚ) + 1) by rw [oddprod, prod_range_succ]; rfl, pow_succ (17 : ℚ) (j + 1)]; ring
  have h0 := a_step j; have h1 := a_step (j + 1)
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_assoc, Nat.reduceAdd] at h1
  linear_combination h1 - 17 * (2 * (j : ℚ) + 1) * h0 - ht
