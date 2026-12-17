import OMAStatements.S_oeis_a392003
import Mathlib

open OMA.S_oeis_a392003

private def dot (n : ℕ) (p : ℤ) : Prop := p = 1 - n ∨ 2 - (n : ℤ) ≤ p ∧ p ≤ n ∧ 2 ∣ ((n : ℤ) - p)

private lemma pat (n : ℕ) (hn : 1 ≤ n) : ∀ p : ℤ, ca163 n p = true ↔ ¬ dot n p := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro p
    have ha : ca163 0 (p - 1) = true ↔ p - 1 = 0 := by simp [ca163]
    have hb : ca163 0 p = true ↔ p = 0 := by simp [ca163]
    have hc : ca163 0 (p + 1) = true ↔ p + 1 = 0 := by simp [ca163]
    rw [show ca163 1 p = rule163 (ca163 0 (p - 1)) (ca163 0 p) (ca163 0 (p + 1)) from rfl]
    generalize ca163 0 (p - 1) = a at *; generalize ca163 0 p = b at *; generalize ca163 0 (p + 1) = c at *
    simp only [dot] at *; cases a <;> cases b <;> cases c <;> simp [rule163] at * <;> push_cast <;> omega
  | succ n _ ih =>
    intro p; have ha := ih (p - 1); have hb := ih p; have hc := ih (p + 1)
    simp only [ca163]; generalize ca163 n (p - 1) = a at *; generalize ca163 n p = b at *; generalize ca163 n (p + 1) = c at *
    simp only [dot] at *; cases a <;> cases b <;> cases c <;> simp [rule163] at * <;> push_cast <;> try omega

private def c (k : ℕ) : ℕ := if k = 0 then 1 else if k = 1 then 0 else if k % 2 = 1 then 1 else 0
private def T (m : ℕ) : ℕ := ∑ k ∈ Finset.range (m + 1), c k * 2 ^ (m - k)

private lemma ts (m : ℕ) : T (m + 1) = 2 * T m + c (m + 1) := by
  unfold T; rw [Finset.sum_range_succ, Finset.mul_sum]; simp only [Nat.sub_self, pow_zero, mul_one]; congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [show m + 1 - k = m - k + 1 by have := Finset.mem_range.mp hk; omega, pow_succ]; ring

private lemma te (n : ℕ) : 6 * T (2 * (n + 1)) + 4 = 7 * 4 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 2 * (n + 1 + 1) = (2 * (n + 1) + 1) + 1 by ring, ts, ts,
      show c (2 * (n + 1) + 1 + 1) = 0 by unfold c; split_ifs <;> omega,
      show c (2 * (n + 1) + 1) = 1 by unfold c; split_ifs <;> omega, pow_succ]; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a392003.main := fun n hn => by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have aeq : A266753 (m + 1) = T (2 * (m + 1)) := Finset.sum_congr rfl fun k hk => congrArg (· * _) <| by
    have h := pat (m + 1) hn ((k : ℤ) - (m + 1 : ℕ))
    have := Finset.mem_range.mp hk; unfold c
    by_cases hb : ca163 (m + 1) ((k : ℤ) - (m + 1 : ℕ)) = true
    · have := h.1 hb; unfold dot at this; rw [if_pos hb]; split_ifs <;> omega
    · have := not_not.1 (mt h.2 hb); unfold dot at this; rw [if_neg hb]; split_ifs <;> omega
  rw [aeq]; have h' : (6 : ℤ) * T (2 * (m + 1)) + 4 = 7 * 4 ^ (m + 1) := by exact_mod_cast te m
  unfold a; rw [pow_mul, pow_mul]; norm_num; omega
