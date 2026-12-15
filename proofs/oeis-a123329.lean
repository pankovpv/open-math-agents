import OMAStatements.S_oeis_a123329
import Mathlib

-- Credit: @sntntHb.

open Finset OMA.S_oeis_a123329

theorem OMA.solution : type_of% @OMA.S_oeis_a123329.main := by
  let f (N : ℕ) : ℤ := ∑ j ∈ Ico 1 (N + 1), ((j : ℤ) - 1 - (N % j : ℕ))
  have hfeq N : f N = ∑ k ∈ Icc 1 N, (A001065 k : ℤ) := by
    induction N with
    | zero => simp [f]
    | succ N ih =>
      rw [sum_Icc_succ_top (by omega), ← ih]; dsimp only [f]; rw [sum_Ico_succ_top (by omega)]
      have hal : (A001065 (N + 1) : ℤ) = ∑ j ∈ Ico 1 (N + 1), if j ∣ N + 1 then (j : ℤ) else 0 := by
        rw [A001065, Nat.properDivisors]; push_cast; rw [sum_filter]
      have hms j (hj : j ∈ Ico 1 (N + 1)) :
          ((j : ℤ) - 1 - ((N + 1) % j : ℕ)) = ((j : ℤ) - 1 - (N % j : ℕ)) - 1 + if j ∣ N + 1 then (j : ℤ) else 0 := by
        have h1 := Nat.mod_add_div (N + 1) j; have h2 := Nat.mod_add_div N j
        rw [Nat.succ_div] at h1
        split_ifs at h1 ⊢
        · have : ((N + 1) % j + j * (N / j + 1) : ℤ) = N + 1 := by exact_mod_cast h1
          have : ((N % j : ℕ) + j * (N / j : ℕ) : ℤ) = N := by exact_mod_cast h2
          push_cast at *; nlinarith
        · have : ((N + 1) % j + j * (N / j + 0) : ℤ) = N + 1 := by exact_mod_cast h1
          have : ((N % j : ℕ) + j * (N / j : ℕ) : ℤ) = N := by exact_mod_cast h2
          push_cast at *; nlinarith
      rw [hal, sum_congr rfl hms, sum_add_distrib, sum_sub_distrib]; simp; ring
  have hrow N : ∑ j ∈ Ico 1 (N + 1), ((M (N + 1) j : ℤ) - M j (N + 1)) = f N :=
    sum_congr rfl fun j hj => by
      have := mem_Ico.1 hj; unfold M
      rw [Nat.mod_eq_of_lt (show j - 1 < N + 1 by omega), Nat.add_sub_cancel]; push_cast
      rw [Nat.cast_sub (by omega)]; push_cast; ring
  have ha m : a m = ∑ k ∈ Icc 1 (m + 1), (A153485 k : ℤ) := by
    unfold a; induction m with
    | zero => simp only [zero_add, Icc_self, sum_singleton]; rw [show (2 : ℕ) = 1 + 1 from rfl, hrow, hfeq]; simp [A153485]
    | succ m ih =>
      rw [show m + 1 + 2 = m + 2 + 1 by ring, sum_Icc_succ_top (show 2 ≤ m + 2 + 1 by omega), ih,
        sum_Icc_succ_top (show 1 ≤ m + 1 + 1 by omega)]
      congr 1; rw [hrow, hfeq]; unfold A153485; push_cast; rfl
  have hconv n : ∑ k ∈ Icc 1 n, (A153485 k : ℤ) = ∑ k ∈ Icc 1 n, (A001065 k : ℤ) * ((n + 1 - k : ℕ) : ℤ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs : ∀ k ∈ Icc 1 n, (A001065 k : ℤ) * ((n + 1 + 1 - k : ℕ) : ℤ) =
          (A001065 k : ℤ) * ((n + 1 - k : ℕ) : ℤ) + A001065 k := fun k hk => by
        have := mem_Icc.1 hk; rw [show n + 1 + 1 - k = n + 1 - k + 1 by omega]; push_cast; ring
      rw [sum_Icc_succ_top (by omega), ih, sum_Icc_succ_top (by omega), sum_congr rfl hs,
        sum_add_distrib, A153485, sum_Icc_succ_top (by omega)]
      push_cast; simp; ring
  have hgauss n : 2 * ∑ k ∈ Icc 1 n, k = n * (n + 1) ∧ 6 * ∑ k ∈ Icc 1 n, k * (n - k + 1) = n * (n + 1) * (n + 2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      have hs : ∀ k ∈ Icc 1 n, k * (n + 1 - k + 1) = k * (n - k + 1) + k := fun k hk => by
        have := mem_Icc.1 hk; rw [show n + 1 - k + 1 = n - k + 1 + 1 by omega]; ring
      rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), sum_congr rfl hs, sum_add_distrib]
      exact ⟨by rw [mul_add, h1]; ring, by rw [show n + 1 - (n + 1) + 1 = 1 by omega, mul_add, mul_add, h2]; nlinarith [h1]⟩
  intro n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h3 : (A175254 (m + 1) : ℤ) - A000292 (m + 1) = ∑ k ∈ Icc 1 (m + 1), (A001065 k : ℤ) * ((m + 1 + 1 - k : ℕ) : ℤ) := by
    have := (hgauss (m + 1)).2
    have hs : ∀ k ∈ Icc 1 (m + 1), ArithmeticFunction.sigma 1 k * (m + 1 - k + 1) =
        A001065 k * (m + 1 + 1 - k) + k * (m + 1 - k + 1) := fun k hk => by
      have := mem_Icc.1 hk
      rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
        show m + 1 + 1 - k = m + 1 - k + 1 by omega, A001065]; ring
    rw [show A000292 (m + 1) = ∑ k ∈ Icc 1 (m + 1), k * (m + 1 - k + 1) by unfold A000292; omega, A175254,
      sum_congr rfl hs, sum_add_distrib]
    push_cast; ring
  exact ⟨by rw [ha m, hconv (m + 1)]; rfl, ha m, by rw [ha m, hconv (m + 1), h3]⟩
