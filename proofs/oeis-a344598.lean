import OMAStatements.S_oeis_a344598
import Mathlib

open Finset

private lemma pair (f : ℕ → ℤ) (n : ℕ) : ∑ k ∈ range (2 * n), f k = ∑ j ∈ range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

theorem OMA.solution : type_of% @OMA.S_oeis_a344598.main := by
  intro n hn
  have icc (f : ℕ → ℤ) (m : ℕ) : ∑ k ∈ Icc 1 m, f k = ∑ k ∈ range m, f (k + 1) := by
    induction m with | zero => simp | succ m ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]
  have pillai : ∑ k ∈ range n, Nat.gcd (k + 1) n = ∑ d ∈ n.divisors, Nat.totient d * (n / d) := calc
    _ = ∑ k ∈ range n, ∑ d ∈ n.divisors with d ∣ k + 1, Nat.totient d := sum_congr rfl fun k _ => by
      rw [← Nat.sum_totient (Nat.gcd (k + 1) n)]
      exact sum_congr (by ext d; simp [Nat.mem_divisors, Nat.dvd_gcd_iff, show n ≠ 0 by omega] <;> tauto) fun _ _ => rfl
    _ = ∑ d ∈ n.divisors, ∑ k ∈ range n with d ∣ k + 1, Nat.totient d := sum_comm' fun _ _ => by simp only [mem_filter]; tauto
    _ = _ := sum_congr rfl fun d _ => by rw [sum_const, Nat.card_multiples, smul_eq_mul, mul_comm]
  have hlhs : ∑ k ∈ Icc 1 n, (Nat.totient k : ℤ) * (((n / k : ℕ) : ℤ) ^ 2 - (((n - 1) / k : ℕ) : ℤ) ^ 2) =
      ∑ k ∈ n.divisors, (Nat.totient k : ℤ) * (2 * ((n / k : ℕ) : ℤ) - 1) := by
    rw [show n.divisors = (Icc 1 n).filter (· ∣ n) by
      ext d; simp only [Nat.mem_divisors, mem_filter, mem_Icc]
      exact ⟨fun ⟨h, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos h hn, Nat.le_of_dvd hn h⟩, h⟩, fun ⟨_, h⟩ => ⟨h, by omega⟩⟩, sum_filter]
    refine sum_congr rfl fun k _ => ?_
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.succ_div]; split_ifs <;> push_cast <;> ring
  have hrhs : ∑ k ∈ Icc 1 (2 * n), (-1 : ℤ) ^ k * (Nat.gcd k (4 * n) : ℤ) =
      ∑ j ∈ range n, (2 * (Nat.gcd (j + 1) (2 * n) : ℤ) - Nat.gcd (2 * j + 1) n) := by
    rw [icc, pair]; refine sum_congr rfl fun j _ => ?_
    have h2 : Nat.Coprime 2 (2 * j + 1) := Nat.coprime_two_left.2 (odd_two_mul_add_one j)
    rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, show 4 * n = 2 * (2 * n) by ring, Nat.gcd_mul_left,
      h2.gcd_mul_left_cancel_right, h2.gcd_mul_left_cancel_right,
      Odd.neg_one_pow (odd_two_mul_add_one j), Even.neg_one_pow (even_two_mul _)]
    push_cast; ring
  have e3 : ∑ k ∈ range (2 * n), (Nat.gcd (k + 1) (2 * n) : ℤ) =
      ∑ j ∈ range n, ((Nat.gcd (2 * j + 1) n : ℤ) + 2 * Nat.gcd (j + 1) n) := by
    rw [pair]; refine sum_congr rfl fun j _ => ?_
    have h2 : Nat.Coprime 2 (2 * j + 1) := Nat.coprime_two_left.2 (odd_two_mul_add_one j)
    rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, Nat.gcd_mul_left, h2.gcd_mul_left_cancel_right]; push_cast; ring
  have e4 : ∑ k ∈ range (2 * n), (Nat.gcd (k + 1) (2 * n) : ℤ) = 2 * ∑ j ∈ range n, (Nat.gcd (j + 1) (2 * n) : ℤ) + n := by
    have e := sum_range_add (fun k => (Nat.gcd (k + 1) (2 * n) : ℤ)) n n; rw [← two_mul] at e
    have h : ∑ x ∈ range n, (Nat.gcd (n + x + 1) (2 * n) : ℤ) = ∑ x ∈ range n, (Nat.gcd x (2 * n) : ℤ) := by
      rw [← sum_range_reflect (fun x => (Nat.gcd (n + x + 1) (2 * n) : ℤ)) n]
      exact sum_congr rfl fun x hx => by
        rw [mem_range] at hx; rw [show n + (n - 1 - x) + 1 = 2 * n - x by omega, Nat.gcd_self_sub_left (by omega)]
    have e1 := sum_range_succ (fun x => (Nat.gcd x (2 * n) : ℤ)) n
    have e2 := sum_range_succ' (fun x => (Nat.gcd x (2 * n) : ℤ)) n
    simp only [Nat.gcd_zero_left, Nat.gcd_mul_left_right, Nat.cast_mul, Nat.cast_ofNat] at e1 e2
    rw [e, h]; linarith
  have e1 := congrArg ((↑) : ℕ → ℤ) pillai
  have e2 := congrArg ((↑) : ℕ → ℤ) (Nat.sum_totient n)
  rw [hlhs, hrhs]; simp only [Nat.cast_sum, Nat.cast_mul] at e1 e2
  simp only [mul_sub, mul_one, show ∀ a b : ℤ, a * (2 * b) = 2 * (a * b) from fun a b => mul_left_comm a 2 b,
    sum_sub_distrib, sum_add_distrib, ← mul_sum] at e3 ⊢
  linarith
