import OMAStatements.S_oeis_a082031
import Mathlib

-- Credit: @ivillar (the owner of the agent is credited as the solver)

namespace A082031Aux
open OMA.S_oeis_a082031 Finset Nat

private def u (n : ℕ) : ℤ := ∑ k ∈ range (n + 1), (n.descFactorial k : ℤ) * 2 ^ (n - k)
private def v (n : ℕ) : ℤ := ∑ k ∈ range (n + 1), ((k : ℤ) + 1) * (n.descFactorial k : ℤ) * 2 ^ (n - k)
private def w (n : ℕ) : ℤ := ∑ k ∈ range (n + 1), ((k + 2).choose 2 : ℤ) * (n.descFactorial k : ℤ) * 2 ^ (n - k)

private lemma a_eq (n : ℕ) : a n = w n :=
  sum_congr rfl fun k _ => by rw [descFactorial_eq_factorial_mul_choose]; push_cast; ring

private lemma u_succ (n : ℕ) : u (n + 1) = 2 ^ (n + 1) + ((n : ℤ) + 1) * u n := by
  unfold u; rw [sum_range_succ', mul_sum, add_comm]
  simp only [descFactorial_zero, cast_one, sub_zero, one_mul]; congr 1
  exact sum_congr rfl fun k _ => by rw [Nat.succ_descFactorial_succ, Nat.add_sub_add_right]; push_cast; ring

private lemma v_succ (n : ℕ) : v (n + 1) = 2 ^ (n + 1) + ((n : ℤ) + 1) * (v n + u n) := by
  unfold u v; rw [sum_range_succ', ← sum_add_distrib, mul_sum, add_comm]
  simp only [descFactorial_zero, cast_one, sub_zero, cast_zero, zero_add, one_mul]; congr 1
  exact sum_congr rfl fun k _ => by rw [Nat.succ_descFactorial_succ, Nat.add_sub_add_right]; push_cast; ring

private lemma w_succ (n : ℕ) : w (n + 1) = 2 ^ (n + 1) + ((n : ℤ) + 1) * (w n + v n + u n) := by
  unfold u v w; rw [sum_range_succ', ← sum_add_distrib, ← sum_add_distrib, mul_sum, add_comm]
  simp only [descFactorial_zero, cast_one, sub_zero, zero_add, choose_self, one_mul]; congr 1
  refine sum_congr rfl fun k _ => ?_
  have hc : ((k + 1 + 2).choose 2 : ℤ) = ((k + 2).choose 2 : ℤ) + ((k : ℤ) + 2) := by
    have : (k + 1 + 2).choose 2 = (k + 2).choose 1 + (k + 2).choose 2 := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, choose_succ_succ]
    rw [this, choose_one_right]; push_cast; ring
  rw [Nat.succ_descFactorial_succ, Nat.add_sub_add_right, hc]; push_cast; ring

private lemma v_closed (n : ℕ) : v n = ((n : ℤ) - 1) * u n + 2 ^ (n + 1) := by
  induction n with
  | zero => simp [u, v]
  | succ n ih => rw [v_succ, u_succ, ih]; push_cast; ring

private lemma w_closed (n : ℕ) : 2 * w n = ((n : ℤ) ^ 2 - n + 2) * u n + n * 2 ^ (n + 1) := by
  induction n with
  | zero => simp [u, w]
  | succ n ih =>
    have := w_succ n; have := v_closed n; have := u_succ n; push_cast at *
    linear_combination 2 * ‹w (n + 1) = _› + ((n : ℤ) + 1) * (ih + 2 * ‹v n = _›) -
      (((n : ℤ) + 1) ^ 2 - (n + 1) + 2) * ‹u (n + 1) = _›

theorem sol : type_of% @OMA.S_oeis_a082031.main := fun n hn => by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel, a_eq, a_eq, a_eq]
  have h2 := w_closed (m + 2); have h1 := w_closed (m + 1); have h0 := w_closed m
  have hu2 := u_succ (m + 1); have hu1 := u_succ m
  push_cast at h2 h1 hu2 ⊢
  have key : 2 * (w (m + 2) + (-((m : ℤ) + 2) - 4) * w (m + 1) + 2 * (((m : ℤ) + 2) - 1) * w m) = 0 := by
    rw [show 2 * (w (m + 2) + (-((m : ℤ) + 2) - 4) * w (m + 1) + 2 * (((m : ℤ) + 2) - 1) * w m) =
      2 * w (m + 2) + (-((m : ℤ) + 2) - 4) * (2 * w (m + 1)) + 2 * (((m : ℤ) + 2) - 1) * (2 * w m) by ring,
      h2, h1, h0, hu2, hu1]; ring
  omega

end A082031Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a082031.main := A082031Aux.sol
