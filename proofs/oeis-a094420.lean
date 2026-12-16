import OMAStatements.S_oeis_a094420
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a094420.main := fun n hn => by
  have pow_exp : ∀ m j : ℕ, j ^ m = ∑ k ∈ range (m + 1), Nat.stirlingSecond m k * k.factorial * j.choose k := fun m => by
    induction m with
    | zero => intro j; simp
    | succ m ih =>
      intro j
      have key (k : ℕ) : j * j.choose k = k * j.choose k + (k + 1) * j.choose (k + 1) := by
        rcases le_or_gt k j with hk | hk
        · have := Nat.choose_succ_right_eq j k
          calc j * j.choose k = (k + (j - k)) * j.choose k := by rw [show k + (j - k) = j by omega]
            _ = _ := by rw [add_mul]; linarith
        · rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega)]; simp
      have e1 : j ^ (m + 1) = ∑ k ∈ range (m + 1),
          (Nat.stirlingSecond m k * k.factorial * (k * j.choose k) +
            Nat.stirlingSecond m k * k.factorial * ((k + 1) * j.choose (k + 1))) := by
        rw [pow_succ, ih j, sum_mul]
        exact sum_congr rfl fun k _ => by rw [mul_assoc, mul_comm (j.choose k) j, key k]; ring
      have e2 : ∑ k ∈ range (m + 2), Nat.stirlingSecond (m + 1) k * k.factorial * j.choose k =
          ∑ k ∈ range (m + 1), ((k + 1) * Nat.stirlingSecond m (k + 1) * (k + 1).factorial * j.choose (k + 1) +
            Nat.stirlingSecond m k * k.factorial * ((k + 1) * j.choose (k + 1))) := by
        rw [sum_range_succ']
        simp only [Nat.stirlingSecond_succ_zero, zero_mul, add_zero, Nat.stirlingSecond_succ_succ]
        exact sum_congr rfl fun k _ => by rw [Nat.factorial_succ]; ring
      have e3 : ∑ k ∈ range (m + 1), Nat.stirlingSecond m k * k.factorial * (k * j.choose k) =
          ∑ k ∈ range (m + 1), (k + 1) * Nat.stirlingSecond m (k + 1) * (k + 1).factorial * j.choose (k + 1) := by
        rw [sum_range_succ', sum_range_succ, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self m)]
        simp only [zero_mul, mul_zero, add_zero]; exact sum_congr rfl fun _ _ => by ring
      rw [e1, e2, sum_add_distrib, sum_add_distrib, e3]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set z : ℝ := (n : ℝ) / ((n : ℝ) + 1) with hzdef
  have hz : ‖z‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hzdef, div_lt_one hn1]; linarith
  have h1z : 1 - z = 1 / ((n : ℝ) + 1) := by rw [hzdef]; field_simp; ring
  have hch (k : ℕ) : HasSum (fun j : ℕ => (j.choose k : ℝ) * z ^ j) (z ^ k / (1 - z) ^ (k + 1)) := by
    have h0 : ∑ i ∈ range k, (i.choose k : ℝ) * z ^ i = 0 :=
      sum_eq_zero fun i hi => by rw [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]; simp
    refine (hasSum_nat_add_iff' (f := fun j : ℕ => (j.choose k : ℝ) * z ^ j) k).mp ?_
    rw [h0, sub_zero, div_eq_mul_one_div,
      show (fun m : ℕ => ((m + k).choose k : ℝ) * z ^ (m + k)) = fun m => z ^ k * (((m + k).choose k : ℝ) * z ^ m) by funext m; rw [pow_add]; ring]
    exact (hasSum_choose_mul_geometric_of_norm_lt_one k hz).mul_left (z ^ k)
  have hs := hasSum_sum (f := fun k j : ℕ => ((Nat.stirlingSecond n k : ℝ) * (k.factorial : ℝ)) * ((j.choose k : ℝ) * z ^ j))
    (s := range (n + 1)) (fun k _ => (hch k).mul_left _)
  convert hs using 1
  · funext j
    have : ((j : ℝ) ^ n) = ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : ℝ) * (k.factorial : ℝ) * (j.choose k : ℝ) := by
      exact_mod_cast pow_exp n j
    rw [this, sum_mul]; exact sum_congr rfl fun _ _ => by ring
  · unfold OMA.S_oeis_a094420.a; push_cast; rw [mul_sum]
    exact sum_congr rfl fun k _ => by rw [h1z, hzdef, div_pow, one_div, inv_pow, pow_succ]; field_simp
