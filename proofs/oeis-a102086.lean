import OMAStatements.S_oeis_a102086
import Mathlib

-- Credit: @Squee451.

open Finset Polynomial OMA.S_oeis_a102086

theorem OMA.solution : type_of% @OMA.S_oeis_a102086.main := by
  have p0 m : P m 0 = 1 := by simp [P]
  have pd m : P m m = X ^ m := by cases m <;> simp [P]
  have ps m k (h : k < m) : P (m + 1) (k + 1) = P (m + 1) k + C ((k : ℤ) + 2) * P m (k + 1) := by
    rw [P]; simp [Nat.ne_of_lt h, h]
  have cabv m K r (hK : K ≤ m) (hr : K < r) : (P m K).coeff r = 0 := by
    induction m generalizing K r with
    | zero => obtain rfl : K = 0 := Nat.eq_zero_of_le_zero hK; simp [p0, coeff_one, show r ≠ 0 by omega]
    | succ m ih =>
      induction K with
      | zero => simp [p0, coeff_one, show r ≠ 0 by omega]
      | succ k ihk =>
        by_cases hk : k = m
        · subst k; rw [pd]; simp [coeff_X_pow, show r ≠ m + 1 by omega]
        · rw [ps m k (by omega), coeff_add, coeff_C_mul, ihk (by omega) (by omega), ih (k + 1) r (by omega) hr]; simp
  have psh m K N (hK : K ≤ m) (hN : K < N) :
      P (m + 1) K = ∑ i ∈ range N, C ((P m K).coeff i) * P (i + 1) i := by
    induction m generalizing K with
    | zero => obtain rfl : K = 0 := Nat.eq_zero_of_le_zero hK; simp [p0, coeff_one, show 0 < N by omega]
    | succ m ih =>
      induction K with
      | zero => simp [p0, coeff_one, show 0 < N by omega]
      | succ k ihk =>
        by_cases hk : k = m
        · subst k; rw [pd]; simp [coeff_X_pow, show m + 1 < N by omega]
        · rw [ps (m + 1) k (by omega)]
          conv_lhs => rw [ihk (by omega) (by omega), ih (k + 1) (by omega) hN]
          rw [ps m k (by omega)]
          simp only [coeff_add, coeff_C_mul, map_add, map_mul, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  have ceq n k : (P (n + 1) n).coeff k = (T n k : ℤ) := by
    induction n using Nat.strong_induction_on generalizing k with
    | h n ih =>
      rcases lt_trichotomy k n with hkn | rfl | hnk
      · cases n with
        | zero => omega
        | succ n =>
          rw [ps (n + 1) n (by omega), pd, psh (n + 1) n (n + 1) (by omega) (by omega), coeff_add, finsetSum_coeff,
            T, if_neg (show k ≠ n + 1 by omega), dif_pos (show k < n + 1 by omega), Nat.add_sub_cancel,
            Fin.sum_univ_eq_sum_range (fun i => T n i * T i k) (n + 1)]
          simp only [coeff_C_mul, coeff_X_pow, if_neg (show k ≠ n + 1 by omega), mul_zero, add_zero, Nat.cast_sum, Nat.cast_mul]
          exact sum_congr rfl fun i hi => by rw [ih n (by omega) i, ih i (by simpa using hi) k]
      · rw [T]; simp only [ite_true]
        cases k with
        | zero => simp [p0]
        | succ k =>
          rw [ps (k + 1) k (by omega), coeff_add, coeff_C_mul, pd, coeff_X_pow_self,
            cabv (k + 2) k (k + 1) (by omega) (by omega)]; push_cast; ring
      · rw [cabv (n + 1) n k (by omega) hnk, T]
        simp [show k ≠ n by omega, show ¬ k < n by omega]
  intro n; ext k
  rw [finsetSum_coeff]; simp only [coeff_C_mul_X_pow]
  by_cases hk : k < n + 1
  · simpa [mem_range, hk] using (ceq n k).symm
  · simp [mem_range, hk, cabv (n + 1) n k (by omega) (by omega)]
