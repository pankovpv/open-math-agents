import OMAStatements.S_oeis_a338722
import Mathlib

open Finset OMA.S_oeis_a338722

theorem OMA.solution : type_of% @OMA.S_oeis_a338722.main := fun n _ => by
  have te (t k : ℕ) : partTotal t k = k * t + firstRow k := by simp [partTotal, firstRow, sum_add_distrib, Nat.mul_comm]
  have rp (j : ℕ) : 0 < firstRow (j + 1) := by simp [firstRow, sum_range_succ]
  have tg (t j : ℕ) : t < partTotal t (j + 1) := by rw [te, Nat.add_mul]; have := rp j; omega
  have sl (j t : ℕ) : (∑ q ∈ range n, if partTotal t (j + 1) = q + 1 then (if t = 0 then 1 else 2) else 0) =
      if partTotal t (j + 1) ≤ n then (if t = 0 then 1 else 2) else 0 := by
    have := tg t j
    by_cases hle : partTotal t (j + 1) ≤ n
    · rw [if_pos hle, sum_eq_single (partTotal t (j + 1) - 1), if_pos (by omega)]
      · intros; exact if_neg (by omega)
      · intro hn; exact (hn (mem_range.mpr (by omega))).elim
    · rw [if_neg hle]; exact sum_eq_zero fun q hq => if_neg (by simp at hq; omega)
  have sc (j : ℕ) : (∑ t ∈ range n, if partTotal t (j + 1) ≤ n then (if t = 0 then 1 else 2) else 0) = column n (j + 1) := by
    unfold column
    by_cases h : firstRow (j + 1) ≤ n
    · let m := (n - firstRow (j + 1)) / (j + 1)
      have := rp j; have hm : m < n := (Nat.div_le_self _ _).trans_lt (by omega)
      have he (t : ℕ) : partTotal t (j + 1) ≤ n ↔ t < m + 1 := by
        rw [te, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by omega : 0 < j + 1), Nat.mul_comm t]; omega
      simp_rw [he, if_pos h]
      rw [show (∑ t ∈ range n, if t < m + 1 then (if t = 0 then 1 else 2) else 0) = ∑ t ∈ range (m + 1), if t = 0 then 1 else 2 by
          rw [← sum_filter]; congr 1; ext; simp [mem_filter, mem_range]; omega]
      exact (show ∀ k, (∑ t ∈ range (k + 1), if t = 0 then 1 else 2) = 2 * k + 1 by
        intro k; induction k <;> simp_all [sum_range_succ] <;> omega) m
    · rw [if_neg h]; exact sum_eq_zero fun _ _ => by rw [te]; exact if_neg (by omega)
  unfold row level; symm
  calc _ = ∑ q ∈ range n, ∑ j ∈ range n, ∑ t ∈ range n, if partTotal t (j + 1) = q + 1 then (if t = 0 then 1 else 2) else 0 := by
        refine sum_congr rfl fun q hq => ?_
        have hqn := mem_range.mp hq
        calc _ = ∑ j ∈ range n, weight (q + 1) (j + 1) := sum_subset (range_mono (by omega)) fun j _ hj => by
              rw [mem_range, not_lt] at hj
              have hr : j + 1 ≤ firstRow (j + 1) := by simpa [firstRow] using sum_le_sum fun i (_ : i ∈ range (j + 1)) => (by omega : 1 ≤ i + 1)
              unfold weight; exact sum_eq_zero fun _ _ => by rw [te]; exact if_neg (by omega)
          _ = _ := sum_congr rfl fun j _ => by
              unfold weight; exact sum_subset (range_mono (by omega)) fun t _ ht => if_neg (by have := tg t j; simp at ht; omega)
    _ = ∑ j ∈ range n, column n (j + 1) := by rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [sum_comm]; simp_rw [sl]; exact sc j
