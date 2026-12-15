import OMAStatements.S_oeis_a352650
import Mathlib

/-!
Proof of both A352650 conjectures (Werner Schulte, 2022).
Sources: https://oeis.org/A352650 and https://oeis.org/A326326.
The first identity is polynomial evaluation at -n, established by the defining
recurrences. The second follows from the triangle's second-order row recurrence:
its columns propagate the forcing terms of the shifted sequence T(n+k,k).
The proof covers all source ranges and all boundary cases.
-/
open Finset Polynomial

open OMA.S_oeis_a352650 in
theorem OMA.solution : type_of% @OMA.S_oeis_a352650.main := by
  have hab (n k : ℕ) (h : n < k) : T n k = 0 := by cases n <;> simp [T] <;> omega
  have hdg (n : ℕ) : T n n = 1 := by cases n with | zero => simp [T] | succ n => simp [T, hab n (n + 1) (by omega)]
  have hst (n k : ℕ) (h : k ≤ n + 1) : T (n + 1) k = (n + 1 : ℚ) * T n k + (-1) ^ (n + 1 - k) := by simp [T, h]
  have hsb (n : ℕ) : T (n + 1) n = n := by rw [hst _ _ (by omega), hdg]; norm_num
  have h2 (n k : ℕ) (h : k ≤ n + 1) : T (n + 2) k = (n + 1 : ℚ) * (T (n + 1) k + T n k) := by
    by_cases hk : k ≤ n
    · rw [hst (n + 1) k (by omega), hst n k (by omega), show n + 1 + 1 - k = n + 1 - k + 1 by omega, pow_succ]
      push_cast; ring
    · obtain rfl : k = n + 1 := by omega
      rw [hsb (n + 1), hdg, hab n (n + 1) (by omega)]; push_cast; ring
  constructor
  · intro n k h
    have hTe : ∀ m, k ≤ m → T m k = (-1) ^ (m - k) * (R (m - k)).eval (-(m : ℚ)) := by
      intro m; induction m with
      | zero =>
        intro hk
        obtain rfl : k = 0 := by omega
        simp [T, R]
      | succ m ih =>
        intro hk
        by_cases he : k = m + 1
        · subst he; simp [hdg, R]
        · rw [hst m k hk, ih (by omega), show m + 1 - k = m - k + 1 by omega, pow_succ]
          have hRs (j : ℕ) (x : ℚ) : (R (j + 1)).eval x = 1 + x * (R j).eval (x + 1) := by
            simp only [R, sum_range_succ', eval_finsetSum, ascPochhammer_succ_left,
              eval_mul, eval_X, eval_comp, eval_add, eval_one, ascPochhammer_zero, ← mul_sum]; ring
          rw [hRs]; push_cast; rw [show -((m : ℚ) + 1) + 1 = -(m : ℚ) by ring]; ring
    have hRd : (R (n - k)).natDegree ≤ n - k := natDegree_sum_le_of_forall_le _ _ fun j hj => by
      rw [ascPochhammer_natDegree]; simpa using mem_range.mp hj
    rw [hTe n h, eval_eq_sum_range' (n := n - k + 1) (by omega), mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [show n + k + i = n - k + 2 * k + i by omega, neg_pow]
    simp only [pow_add, pow_mul, B]; norm_num; ring
  · intro n k hk hkn
    let f (i : ℕ) : ℚ := if i = 0 then 1 else if i = 1 then k else k * (T (i - 1 + k) k + T (i - 2 + k) k)
    let cv (m : ℕ) := ∑ i ∈ range (m + 1), T m i * f i
    have hcs (m : ℕ) : cv m = T (m + k) k := by
      induction m using Nat.twoStepInduction with
      | zero => simp [cv, f, hdg]
      | one => norm_num [cv, sum_range_succ, f, T, hsb, show 1 + k = k + 1 by omega]
      | more m ih0 ih1 =>
        have hcr : cv (m + 2) = (m + 1 : ℚ) * (cv (m + 1) + cv m) + f (m + 2) := by
          have hz : ∑ i ∈ range (m + 2), T m i * f i = cv m := by
            rw [sum_range_succ]; simp [hab m (m + 1) (by omega), cv]
          rw [show cv (m + 2) = ∑ i ∈ range (m + 2), T (m + 2) i * f i + f (m + 2) by
            dsimp only [cv]; rw [sum_range_succ, hdg, one_mul]]
          congr 1; rw [← hz]; change _ = (m + 1 : ℚ) * ((∑ i ∈ range (m + 2), T (m + 1) i * f i) + _)
          rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun i hi => by rw [h2 m i (by have := mem_range.mp hi; omega)]; ring
        rw [hcr, ih0, ih1, show m + 2 + k = m + k + 2 by omega, h2 (m + k) k (by omega)]
        simp (disch := omega) [f, Nat.add_comm, Nat.add_assoc]; ring
    have h := (hcs (n - k)).symm
    dsimp only [cv] at h
    rw [Nat.sub_add_cancel hkn, sum_range_succ'] at h
    simp only [show f 0 = 1 by simp [f], mul_one] at h
    rw [h, add_comm]; congr 1
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, Nat.add_comm 1]
    refine sum_congr rfl fun i _ => ?_
    have hfe : f (i + 1) = T (i + 1 + k) k * k / (i + 1 + k - 1 : ℚ) := by
      rcases i with _ | m
      · have kne : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
        simp [f, show 1 + k = k + 1 by omega, hsb, kne]
      · refine (eq_div_iff (by push_cast; linarith [Nat.cast_nonneg (α := ℚ) m, Nat.cast_nonneg (α := ℚ) k])).mpr ?_
        rw [show m + 1 + 1 + k = m + k + 2 by omega, h2 (m + k) k (by omega)]
        simp (disch := omega) [f, Nat.add_comm, Nat.add_assoc]
        rw [show 1 + (m + 1) - 2 = m by omega]; ring
    rw [hfe]; push_cast; ring
