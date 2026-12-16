import OMAStatements.S_oeis_a209998
import Mathlib

open OMA.S_oeis_a209998 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a209998.main := fun n hn => by
  have high : ∀ m k, m < k → (uv m).1 k = 0 ∧ (uv m).2 k = 0 := fun m => by
    induction m with
    | zero => intro k hk; simp [uv, show k ≠ 0 by omega]
    | succ m ih => intro k hk; have := ih (k - 1) (by omega); have := ih k (by omega); simp only [uv, show k ≠ 0 by omega, if_false]; omega
  have top : ∀ m, (uv m).1 m = 3 ^ m ∧ (uv m).2 m = 3 ^ m := fun m => by
    induction m with
    | zero => simp [uv]
    | succ m ih =>
      simp only [uv, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, (high m (m + 1) (by omega)).1, add_zero, ih.1, ih.2]
      constructor <;> ring
  have sub : ∀ m, 1 ≤ m → 9 * (uv m).1 (m - 1) = (2 * m + 1) * 3 ^ m ∧ 9 * (uv m).2 (m - 1) = 2 * (m + 2) * 3 ^ m := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      obtain ⟨hU, hV⟩ := ih
      have hu : (uv (m + 1)).1 m = (uv m).1 (m - 1) + 2 * (uv m).2 (m - 1) := by simp only [uv, show m ≠ 0 by omega, if_false]
      have hv : (uv (m + 1)).2 m = (uv (m + 1)).1 m + 3 ^ m := by simp only [uv, show m ≠ 0 by omega, if_false, (top m).1]
      simp only [Nat.add_sub_cancel]; rw [hv, hu]; zify at hU hV ⊢
      exact ⟨by linear_combination hU + 2 * hV, by linear_combination hU + 2 * hV⟩
  have split : ∀ (f : ℕ → ℕ) N, ∑ k ∈ range (3 * N + 1), f k = ∑ k ∈ range (N + 1), f (3 * k) + ∑ k ∈ range N, (f (3 * k + 1) + f (3 * k + 2)) := fun f N => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 3 * (N + 1) + 1 = 3 * N + 1 + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, ih,
        sum_range_succ (fun k => f (3 * k)) (N + 1), sum_range_succ (fun k => f (3 * k + 1) + f (3 * k + 2)) N,
        show 3 * N + 1 + 1 = 3 * N + 2 by ring, show 3 * N + 2 + 1 = 3 * (N + 1) by ring]; ring
  have gsum : ∀ j, 3 * ∑ k ∈ range (3 ^ j + 1), Nat.gcd k (3 ^ j) = 2 * (j + 3) * 3 ^ j := fun j => by
    induction j with
    | zero => decide
    | succ j ih =>
      have cop (k r : ℕ) (hr : r = 1 ∨ r = 2) : Nat.gcd (3 * k + r) (3 ^ (j + 1)) = 1 :=
        Nat.Coprime.pow_right _ (by rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; omega)
      have e2 : ∑ k ∈ range (3 ^ j), (Nat.gcd (3 * k + 1) (3 * 3 ^ j) + Nat.gcd (3 * k + 2) (3 * 3 ^ j)) = ∑ _k ∈ range (3 ^ j), 2 :=
        sum_congr rfl fun k _ => by rw [show 3 * 3 ^ j = 3 ^ (j + 1) by ring, cop k 1 (Or.inl rfl), cop k 2 (Or.inr rfl)]
      rw [show 3 ^ (j + 1) = 3 * 3 ^ j by ring, split,
        sum_congr rfl fun k _ => Nat.gcd_mul_left 3 k (3 ^ j), e2, ← mul_sum]
      simp only [sum_const, card_range, smul_eq_mul]; nlinarith
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold T A199923
  rw [show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega, if_neg (by omega)]
  have hV := (sub m (by omega)).2
  have hS := gsum (m - 1)
  rw [show m - 1 + 3 = m + 2 by omega] at hS
  rw [show 3 ^ m = 3 * 3 ^ (m - 1) by rw [← pow_succ']; congr 1; omega] at hV
  nlinarith
