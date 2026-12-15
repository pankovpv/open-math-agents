import OMAStatements.S_oeis_a054149
import Mathlib

-- Credit: @rgoldman73-dev (Codex).

open OMA.S_oeis_a054149 PowerSeries

private def Cseq : ℕ → ℚ
  | 0 => 1 / 2
  | 1 => 2
  | k + 2 => 4 * Cseq (k + 1) - 2 * Cseq k

theorem OMA.solution : type_of% @OMA.S_oeis_a054149.main := by
  have hpre k : Cseq (k + 1) = 3 * Cseq k + ∑ j ∈ Finset.range k, Cseq j + 1 / 2 := by
    induction k with
    | zero => norm_num [Cseq]
    | succ k ih => rw [show k + 1 + 1 = k + 2 by omega, Cseq, Finset.sum_range_succ]; linarith
  have hwt k : Cseq k = ((k : ℚ) + 1) / 2 + ∑ j ∈ Finset.range k, ((k : ℚ) - j + 1) * Cseq j := by
    induction k with
    | zero => norm_num [Cseq]
    | succ k ih =>
      rw [hpre, Finset.sum_range_succ]; push_cast
      rw [show (∑ j ∈ Finset.range k, ((k : ℚ) + 1 - j + 1) * Cseq j) =
          (∑ j ∈ Finset.range k, ((k : ℚ) - j + 1) * Cseq j) + ∑ j ∈ Finset.range k, Cseq j by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring]
      linarith
  have hisum (n k j : ℕ) (hk : k ≤ n) (hj : j ≤ k) :
      (∑ i ∈ Finset.Icc (n - k + j) n, ((i : ℚ) - j / 2)) = ((k : ℚ) - j + 1) * ((n : ℚ) - k / 2) := by
    have haff (l r : ℕ) (z : ℚ) : (∑ i ∈ Finset.Icc l (l + r), ((i : ℚ) - z)) = ((r : ℚ) + 1) * ((l : ℚ) + r / 2 - z) := by
      induction r with
      | zero => simp
      | succ r ih => rw [show l + (r + 1) = l + r + 1 by omega, Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring
    have h := haff (n - k + j) (k - j) ((j : ℚ) / 2)
    rw [show n - k + j + (k - j) = n by omega] at h
    rw [h]; push_cast [Nat.cast_sub hk, Nat.cast_sub hj]; ring
  have hT k : ∀ n, 1 ≤ k → k ≤ n → T n k = ((n : ℚ) - k / 2) * Cseq k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro n hk hn
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      let A : ℚ := (n : ℚ) - ((k : ℚ) + 1) / 2
      rw [T, if_pos hn, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, add_zero]
      have hz : (∑ i ∈ Finset.Icc (n - (k + 1)) n, T i 0) = ((k : ℚ) + 2) * A := by
        simp only [T]; have h := hisum n (k + 1) 0 hn (by omega); norm_num [A, add_assoc] at h ⊢; exact h
      have hs (j : Fin k) : (∑ i ∈ Finset.Icc (n - (k + 1) + (j.1 + 1)) n, T i (j.1 + 1)) =
          A * (((k + 1 : ℕ) : ℚ) - (j.1 + 1 : ℕ) + 1) * Cseq (j.1 + 1) := by
        rw [Finset.sum_congr rfl fun i hi => ih (j.1 + 1) (by have := j.2; omega) i (by omega)
            (by have := (Finset.mem_Icc.mp hi).1; omega),
          ← Finset.sum_mul, hisum n (k + 1) (j.1 + 1) hn (by have := j.2; omega)]
        dsimp [A]; push_cast; ring
      rw [hz]; simp_rw [hs]
      have hw := hwt (k + 1)
      rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ] at hw
      simp only [Fin.val_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one, show Cseq 0 = (1 / 2 : ℚ) from rfl] at hw
      simp only [Nat.cast_add, Nat.cast_one]
      change ((k : ℚ) + 2) * A + (∑ j : Fin k, A * (((k : ℚ) + 1) - ((j.1 : ℚ) + 1) + 1) * Cseq (j.1 + 1)) = A * Cseq (k + 1)
      simp_rw [mul_assoc A]; rw [← Finset.mul_sum]; linear_combination -A * hw
  have haf n (hn : 1 ≤ n) : a n = (3 * (n : ℚ) / 2 - 1) * Cseq n := by
    rw [a, hT n (2 * n - 1) hn (by omega)]; push_cast [Nat.cast_sub (show 1 ≤ 2 * n by omega)]; ring
  have hrec n (hn : 5 ≤ n) : a n = 8 * a (n - 1) - 20 * a (n - 2) + 16 * a (n - 3) - 4 * a (n - 4) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
      show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
    simp (disch := omega) only [haf]; simp only [Cseq]; push_cast; ring
  refine ⟨?_, hrec⟩
  rw [show (2 * X ^ 2 - 4 * X + 1) ^ 2 * mk a =
      mk a - C 8 * (mk a * X ^ 1) + C 20 * (mk a * X ^ 2) - C 16 * (mk a * X ^ 3) + C 4 * (mk a * X ^ 4) by
      norm_num [map_ofNat]; ring,
    show (X * (2 * X ^ 3 - 8 * X ^ 2 + 6 * X + 1) : PowerSeries ℚ) =
      C 2 * X ^ 4 - C 8 * X ^ 3 + C 6 * X ^ 2 + X ^ 1 by norm_num [map_ofNat]; ring]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_C]
  by_cases hn : 5 ≤ n
  · simp (disch := omega) only [if_pos, if_neg]; linarith [hrec n hn]
  · have h0 : a 0 = 0 := by norm_num [a, T]
    interval_cases n <;> norm_num [haf, Cseq, h0]
