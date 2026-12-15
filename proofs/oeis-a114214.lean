import OMAStatements.S_oeis_a114214
import Mathlib

open OMA.S_oeis_a114214 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a114214.main := by
  have hsp (g : ℕ → ℕ) (n : ℕ) :
      ∑ i ∈ range n, g i = (∑ j ∈ range ((n + 1) / 2), g (2 * j)) + ∑ j ∈ range (n / 2), g (2 * j + 1) := by
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more n ih _ =>
      rw [show (n + 2 + 1) / 2 = (n + 1) / 2 + 1 by omega, show (n + 2) / 2 = n / 2 + 1 by omega,
        sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]
      rcases Nat.mod_two_eq_zero_or_one n with e | e
      · rw [show 2 * ((n + 1) / 2) = n by omega, show 2 * (n / 2) + 1 = n + 1 by omega]; omega
      · rw [show 2 * ((n + 1) / 2) = n + 1 by omega, show 2 * (n / 2) + 1 = n by omega]; omega
  have hluc (n k : ℕ) : n.choose k % 2 = ((n % 2).choose (k % 2) * (n / 2).choose (k / 2)) % 2 :=
    Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2)
  have hec (n k : ℕ) : n.choose (2 * k) ≡ (n / 2).choose k [MOD 2] := by
    change _ % 2 = _; rw [hluc]; simp [Nat.mul_comm]
  have hent (a b : ℕ) : parityEntry a b = (a / 2 + b / 2).choose (b / 2) % 2 := by
    rw [parityEntry, hsp]
    simp only [Nat.mul_mod_right, ↓reduceIte, show ∀ k, (2 * k + 1) % 2 ≠ 0 from fun _ => by omega,
      if_false, sum_const_zero, add_zero, show (b + 1 + 1) / 2 = b / 2 + 1 by omega,
      Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Nat.ModEq.sum fun i hi => by rw [Nat.choose_symm (mem_range_succ_iff.mp hi)]; exact (hec a i).mul (hec b i)
  let st (m : ℕ) := ∑ j ∈ range m, (m - 1 - j).choose j % 2
  have hsh (m : ℕ) : st m = ∑ j ∈ range ((m + 1) / 2), (m - 1 - j).choose j % 2 :=
    (sum_subset (range_mono (by omega)) fun k hk h => by
      simp only [mem_range, not_lt] at hk h; rw [Nat.choose_eq_zero_of_lt (by omega)]; rfl).symm
  have hste (m : ℕ) : st (2 * m) = st m := by
    dsimp only [st]; rw [hsp, show (2 * m + 1) / 2 = m by omega, show (2 * m) / 2 = m by omega]
    have ho : ∑ j ∈ range m, (2 * m - 1 - (2 * j + 1)).choose (2 * j + 1) % 2 = 0 :=
      sum_eq_zero fun j hj => by
        have := mem_range.mp hj; rw [hluc]
        simp [show (2 * m - 1 - (2 * j + 1)) % 2 = 0 by omega, show (2 * j + 1) % 2 = 1 by omega]
    rw [ho, add_zero]
    exact sum_congr rfl fun j hj => by
      have := mem_range.mp hj; exact (show (2 * m - 1 - 2 * j) / 2 = m - 1 - j by omega) ▸ hec (2 * m - 1 - 2 * j) j
  have hsto (m : ℕ) : st (2 * m + 1) = st m + st (m + 1) := by
    dsimp only [st]; rw [hsp, show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega, add_comm]
    congr 1
    · exact sum_congr rfl fun j hj => by
        have := mem_range.mp hj
        rw [hluc, show (2 * m + 1 - 1 - (2 * j + 1)) % 2 = 1 by omega, show (2 * j + 1) % 2 = 1 by omega,
          show (2 * m + 1 - 1 - (2 * j + 1)) / 2 = m - 1 - j by omega, show (2 * j + 1) / 2 = j by omega]; simp
    · exact sum_congr rfl fun j hj => by
        have := mem_range.mp hj
        exact (show (2 * m + 1 - 1 - 2 * j) / 2 = m + 1 - 1 - j by omega) ▸ hec (2 * m + 1 - 1 - 2 * j) j
  have hed : ∀ m, edge m = (st m, st (m + 1)) := fun m => by
    induction m using Nat.strong_induction_on with | h m ih =>
    rcases m with _ | m
    · decide +kernel
    · let k := (m + 1) / 2
      rw [edge, ih k (by dsimp [k]; omega)]
      rcases Nat.mod_two_eq_zero_or_one (m + 1) with h | h
      · simp only [h, ↓reduceIte]
        change (st k, st k + st (k + 1)) = (st (m + 1), st (m + 1 + 1))
        rw [show m + 1 = 2 * k by dsimp [k]; omega, hste, hsto]
      · simp only [h, Nat.reduceEqDiff, ↓reduceIte]
        change (st k + st (k + 1), st (k + 1)) = (st (m + 1), st (m + 1 + 1))
        rw [show m + 1 + 1 = 2 * (k + 1) by dsimp [k]; omega, show m + 1 = 2 * k + 1 by dsimp [k]; omega, hste, hsto]
  intro n
  rw [fareyDenominator, hed, add_comm, diagonal, hsp, hsh (n / 2 + 1), hsh (n / 2)]
  congr 1
  · exact sum_congr rfl fun j hj => by
      have := mem_range.mp hj
      rw [hent, ← Nat.choose_symm_add, show (2 * j) / 2 + (n - 2 * (2 * j)) / 2 = n / 2 + 1 - 1 - j by omega]
      congr 2; omega
  · exact sum_congr rfl fun j hj => by
      have := mem_range.mp hj
      rw [hent, ← Nat.choose_symm_add, show (2 * j + 1) / 2 + (n - 2 * (2 * j + 1)) / 2 = n / 2 - 1 - j by omega]
      congr 2; omega
