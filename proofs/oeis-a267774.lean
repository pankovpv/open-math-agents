import OMAStatements.S_oeis_a267774
import Mathlib

open OMA.S_oeis_a267774 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a267774.main := by
  have r_eq (l c r : Bool) : Nat.testBit 207 (4 * l.toNat + 2 * c.toNat + r.toNat) = (!l || c) := by
    cases l <;> cases c <;> cases r <;> decide
  have st_s (n : ℕ) (x : ℤ) : state 207 (n + 1) x = decide (x ≠ 1) := by
    induction n generalizing x with
    | zero => show step 207 (state 207 0) x = _; simp only [step, r_eq, state]; rw [Bool.eq_iff_iff]; simp; omega
    | succ n ih => show step 207 (state 207 (n + 1)) x = _; simp only [step, r_eq, ih]; rw [Bool.eq_iff_iff]; simp; omega
  have g2 (m : ℕ) : ∑ i ∈ Finset.range m, 2 ^ i + 1 = 2 ^ m := by
    induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have aZ (k : ℕ) : (a (k + 1) : ℤ) + 1 + 2 ^ k = 2 ^ (2 * (k + 1) + 1) := by
    have hsum : a (k + 1) = ∑ i ∈ Finset.range (2 * (k + 1) + 1), if i = k then 0 else 2 ^ i := by
      unfold a rowValue; rw [show state 207 (k + 1) = fun x => decide (x ≠ 1) from funext (st_s k)]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = k; · subst hi; simp
      · simp [hi]; omega
    have hsp : ∑ i ∈ Finset.range (2 * (k + 1) + 1), (if i = k then 0 else 2 ^ i) + 2 ^ k =
        ∑ i ∈ Finset.range (2 * (k + 1) + 1), 2 ^ i := by
      rw [← show ∑ i ∈ Finset.range (2 * (k + 1) + 1), (if i = k then 2 ^ i else 0) = 2 ^ k by
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))], ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    have := g2 (2 * (k + 1) + 1)
    exact_mod_cast (show a (k + 1) + 1 + 2 ^ k = 2 ^ (2 * (k + 1) + 1) by omega)
  have hrec (n : ℕ) (hn : 3 < n) : (a n : ℤ) = 7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    simp only [Nat.reduceSubDiff]
    linear_combination aZ (m + 3) - 7 * aZ (m + 2) + 14 * aZ (m + 1) - 8 * aZ m
  refine ⟨hrec, ?_⟩
  have h03 : a 0 = 1 ∧ a 1 = 6 ∧ a 2 = 29 ∧ a 3 = 123 := by decide
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp),
    show ((1 - X) * (1 - 2 * X) * (1 - 4 * X) : ℚ⟦X⟧) = 1 - 7 * X + 14 * X ^ 2 - 8 * X ^ 3 by ring]
  ext n
  rcases n with _ | _ | _ | _ | n <;>
    simp [A, mul_sub, mul_add, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C, ← map_ofNat C, coeff_X, h03]
  all_goals try norm_num
  have hq : (a (n + 4) : ℚ) = 7 * a (n + 3) - 14 * a (n + 2) + 8 * a (n + 1) := by
    have := hrec (n + 4) (by omega); simp only [Nat.reduceSubDiff] at this; exact_mod_cast this
  linarith
