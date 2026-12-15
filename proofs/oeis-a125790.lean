import OMAStatements.S_oeis_a125790
import Mathlib

-- Credit: @follperson, @xor2k.

open Finset OMA.S_oeis_a125790 PowerSeries

private def F : ℕ → ℕ → ℤ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | n + 1, k + 1 => T (n + 1) k

theorem OMA.solution : type_of% @OMA.S_oeis_a125790.main := by
  have hFs n k : F n (k + 1) = (T n k : ℤ) := by cases n <;> simp [F, T]
  have hdbl n : ∀ (f : ℕ → ℤ) (a : ℕ), (fwdDiff 1)^[n] f = 0 → (fwdDiff 1)^[n] (fun k => f (2 * k + a)) = 0 := by
    induction n with
    | zero => intro f a h; ext k; exact congrFun h (2 * k + a)
    | succ n ih =>
      intro f a h
      rw [Function.iterate_succ_apply] at h ⊢
      have st : fwdDiff 1 (fun k => f (2 * k + a)) =
          (fun k => fwdDiff 1 f (2 * k + a)) + (fun k => fwdDiff 1 f (2 * k + (a + 1))) := by
        ext k; simp only [fwdDiff, Pi.add_apply]
        rw [show 2 * (k + 1) + a = 2 * k + (a + 1) + 1 by omega, show 2 * k + a + 1 = 2 * k + (a + 1) by omega]; abel
      rw [st, fwdDiff_iter_add, ih _ a h, ih _ (a + 1) h]; simp
  have hdz n : (fwdDiff 1)^[n + 1] (F n) = 0 := by
    induction n with
    | zero => ext k; simp [fwdDiff, F]
    | succ n ih =>
      rw [Function.iterate_succ_apply, show fwdDiff 1 (F (n + 1)) = fun k => F n (2 * k + 1) by
        ext k; cases k with | zero => cases n <;> simp [fwdDiff, F, T] | succ k => simp [fwdDiff, hFs, T]]
      exact hdbl (n + 1) (F n) 1 ih
  have hcp m : ∀ j, coeff j ((1 - X : PowerSeries ℤ) ^ m) = (-1) ^ j * (m.choose j : ℤ) := by
    induction m with
    | zero => intro j; cases j <;> simp [coeff_one]
    | succ m ih =>
      intro j; rw [pow_succ, mul_sub, mul_one, map_sub]
      cases j with
      | zero => simp [ih]
      | succ j => rw [coeff_succ_mul_X, ih, ih, Nat.choose_succ_succ]; push_cast; ring
  intro n hn
  let s i' := ∑ j ∈ range (i' + 1), ((n + 1).choose j : ℤ) * T n (i' - j) * (-1) ^ j
  have hR i' : (X : PowerSeries ℤ) ^ i' * ∑ j ∈ range (i' + 1),
      ((n + 1).choose j : PowerSeries ℤ) * (T n (i' - j) : PowerSeries ℤ) * (-1) ^ j = C (s i') * X ^ i' := by
    rw [mul_comm]; congr 1; simp [s, map_sum]
  ext i
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    show (∑ j ∈ range (i + 1), coeff j ((1 - X : PowerSeries ℤ) ^ (n + 1)) * coeff (i - j) (mk fun k => (T n k : ℤ))) =
      s i from sum_congr rfl fun j _ => by rw [hcp, coeff_mk]; ring]
  simp only [hR, map_sum, coeff_C_mul_X_pow]
  rw [sum_ite_eq (range n) i]
  by_cases h : i < n
  · simp [h, s]
  · simp only [mem_range, h, if_false]
    have hz := congrFun (hdz n) (i - n)
    rw [fwdDiff_iter_eq_sum_shift, ← sum_range_reflect] at hz
    simp only [Pi.zero_apply] at hz
    have key : ∑ j ∈ range (n + 2), ((n + 1).choose j : ℤ) * F n (i + 1 - j) * (-1) ^ j = 0 := by
      rw [← hz]; refine sum_congr rfl fun j hj => ?_
      have hj' : j ≤ n + 1 := by have := mem_range.mp hj; omega
      rw [show n + 1 + 1 - 1 - j = n + 1 - j by omega, Nat.sub_sub_self hj', Nat.choose_symm hj',
        show i - n + (n + 1 - j) • (1 : ℕ) = i + 1 - j by simp only [nsmul_eq_mul, Nat.cast_id, mul_one]; omega]
      simp only [zsmul_eq_mul]; push_cast; ring
    rcases (show n ≤ i by omega).eq_or_lt with rfl | hlt
    · rw [sum_range_succ] at key
      have f0 : F n 0 = 0 := by cases n <;> simp_all [F]
      simp only [Nat.sub_self, f0, mul_zero, zero_mul, add_zero] at key
      rw [← key]; exact sum_congr rfl fun j hj => by have := mem_range.mp hj; rw [show n + 1 - j = n - j + 1 by omega, hFs]
    · dsimp only [s]
      rw [← sum_subset (range_subset_range.mpr (show n + 2 ≤ i + 1 by omega)) fun j _ hj => by
          have : n + 1 < j := by simp only [mem_range, not_lt] at hj; omega
          simp [Nat.choose_eq_zero_of_lt this], ← key]
      exact sum_congr rfl fun j hj => by have := mem_range.mp hj; rw [show i + 1 - j = i - j + 1 by omega, hFs]
