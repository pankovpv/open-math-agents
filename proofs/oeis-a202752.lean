import OMAStatements.S_oeis_a202752
import Mathlib

open OMA.S_oeis_a202752 Matrix PowerSeries
open scoped PowerSeries

private def v (n : ℕ) : Row → ℤ := (transition ^ n) *ᵥ fun _ => 1

private lemma st (n : ℕ) : v (n + 1) = transition *ᵥ v n := by simp only [v, pow_succ', mulVec_mulVec]

private lemma df (n : ℕ) :
    v (n + 7) = (7 : ℕ) • v (n + 6) - (21 : ℕ) • v (n + 5) + (35 : ℕ) • v (n + 4)
      - (35 : ℕ) • v (n + 3) + (21 : ℕ) • v (n + 2) - (7 : ℕ) • v (n + 1) + v n := by
  induction n with
  | zero => exact funext (by decide +kernel)
  | succ n ih => apply Eq.trans (st (n + 7)); conv_lhs => rw [ih]
                 simp only [mulVec_add, mulVec_sub, mulVec_smul, ← st]

private lemma rec7 (n : ℕ) (hn : 7 < n) :
    a n = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4) +
      21 * a (n - 5) - 7 * a (n - 6) + a (n - 7) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  simpa [a, v, Matrix.mulVec, dotProduct, nsmul_eq_mul] using congrFun (df m) 0

theorem OMA.solution : type_of% @OMA.S_oeis_a202752.main := by
  refine ⟨?_, rec7⟩
  let S := mk a
  change _ * S = _
  rw [show (1 - X) ^ 7 * S = S - (7 : ℕ) • (S * X ^ 1) + (21 : ℕ) • (S * X ^ 2) -
        (35 : ℕ) • (S * X ^ 3) + (35 : ℕ) • (S * X ^ 4) - (21 : ℕ) • (S * X ^ 5) +
        (7 : ℕ) • (S * X ^ 6) - S * X ^ 7 by simp only [nsmul_eq_mul]; ring,
      show (X * (1 - 3 * X + 10 * X ^ 2 - 8 * X ^ 3 + 2 * X ^ 4) : ℤ⟦X⟧) =
        X ^ 1 - (3 : ℕ) • X ^ 2 + (10 : ℕ) • X ^ 3 - (8 : ℕ) • X ^ 4 + (2 : ℕ) • X ^ 5 by
        simp only [nsmul_eq_mul]; ring]
  ext n
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow, S, coeff_mk]
  by_cases hn : 7 < n
  · have := rec7 n hn
    simp (disch := omega) only [if_pos, if_neg, nsmul_eq_mul]; omega
  · interval_cases n <;> decide +kernel
