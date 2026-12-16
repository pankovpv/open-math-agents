import OMAStatements.S_oeis_a267689

open OMA.S_oeis_a267689 Finset PowerSeries

namespace Rule199

private def hole (n : ℕ) (i : ℤ) : Prop := 1 ≤ i ∧ i ≤ n ∧ (i % 2 = 1 ∨ i = n)
private instance (n : ℕ) (i : ℤ) : Decidable (hole n i) := by unfold hole; infer_instance
private def row (n : ℕ) (i : ℤ) : Bool := if hole n i then false else true
private def wt (n j : ℕ) : ℤ := if cell 199 n ((j : ℤ) - n) then (2 : ℤ) ^ (2 * n - j) else 0

private lemma phase (n : ℕ) (hn : 1 ≤ n) (i : ℤ) : cell 199 n i = row n i := by
  induction n, hn using Nat.le_induction generalizing i with
  | base =>
    by_cases h : -1 ≤ i ∧ i ≤ 1
    · obtain ⟨h, h'⟩ := h; interval_cases i <;> decide
    rw [row, if_neg (by unfold hole; omega)]; simp (disch := omega) only [cell, ruleOut, decide_eq_false]; rfl
  | succ n hn ih =>
    simp only [cell, ih]
    by_cases l : hole n (i - 1) <;> by_cases c : hole n i <;> by_cases r : hole n (i + 1) <;> by_cases v : hole (n + 1) i <;>
      simp [row, l, c, r, v] <;> first | decide | (simp only [hole, Nat.cast_succ] at *; omega)

private theorem step (n : ℕ) (hn : 1 ≤ n) : a (n + 1) = 2 * a n + (4 : ℤ) ^ (n + 1) + if n % 2 = 0 then 2 else 0 := by
  have hi : ∑ j ∈ range (2 * n), wt (n + 1) (j + 1) = 2 * ∑ j ∈ range (2 * n), wt n j := by
    rw [mul_sum]; refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    simp only [wt, phase (n + 1) (by omega), phase n hn, show ((j + 1 : ℕ) : ℤ) - (n + 1 : ℕ) = (j : ℤ) - n by push_cast; ring, row]
    have he : hole (n + 1) ((j : ℤ) - n) ↔ hole n ((j : ℤ) - n) := by simp only [hole, Nat.cast_succ]; omega
    rw [if_congr he rfl rfl, show 2 * (n + 1) - (j + 1) = (2 * n - j) + 1 by omega, pow_succ]; split <;> simp <;> ring
  have hl : wt (n + 1) 0 = (4 : ℤ) ^ (n + 1) := by
    simp only [wt, phase (n + 1) (by omega), row, Nat.cast_zero, if_neg (show ¬ hole (n + 1) (0 - (n + 1 : ℕ)) by simp only [hole, Nat.cast_succ]; omega), Nat.sub_zero, pow_mul]; norm_num
  have hr : wt (n + 1) (2 * n + 2) = 0 := by
    simp only [wt, phase (n + 1) (by omega), row, if_pos (show hole (n + 1) (((2 * n + 2 : ℕ) : ℤ) - (n + 1 : ℕ)) by simp only [hole]; push_cast; omega)]; rfl
  have hend : wt n (2 * n) = 0 := by
    simp only [wt, phase n hn, row, if_pos (show hole n (((2 * n : ℕ) : ℤ) - n) by simp only [hole]; push_cast; omega)]; rfl
  have hbit : wt (n + 1) (2 * n + 1) = if n % 2 = 0 then 2 else 0 := by
    rw [wt, phase (n + 1) (by omega), row, if_congr (show hole (n + 1) (((2 * n + 1 : ℕ) : ℤ) - (n + 1 : ℕ)) ↔ n % 2 = 1 by simp only [hole]; push_cast; omega) rfl rfl]
    by_cases h : n % 2 = 0
    · simp [h, show 2 * (n + 1) - (2 * n + 1) = 1 by omega]
    · simp [show n % 2 = 1 by omega]
  change (∑ j ∈ range (2 * (n + 1) + 1), wt (n + 1) j) = 2 * (∑ j ∈ range (2 * n + 1), wt n j) + _ + _
  rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, sum_range_succ, show 2 * n + 2 = (2 * n + 1) + 1 by omega,
    sum_range_succ', sum_range_succ (fun j => wt (n + 1) (j + 1)), sum_range_succ (wt n), hi, hl, hend, hbit,
    show 2 * n + 1 + 1 = 2 * n + 2 by omega, hr]; ring

end Rule199

open Rule199 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267689.main := by
  have hrec (n : ℕ) (hn : 5 ≤ n) : (a n : ℚ) = 6 * a (n - 1) - 7 * a (n - 2) - 6 * a (n - 3) + 8 * a (n - 4) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    have h1 := step (k + 1) (by omega); have h2 := step (k + 2) (by omega)
    have h3 := step (k + 3) (by omega); have h4 := step (k + 4) (by omega)
    simp; norm_cast
    by_cases h : k % 2 = 0 <;> simp (disch := omega) only [if_pos, if_neg, pow_add] at h1 h2 h3 h4 <;>
      linear_combination h4 - 4 * h3 - h2 + 4 * h1
  refine ⟨hrec, ?_⟩
  let F := PowerSeries.mk fun n => (a n : ℚ)
  rw [show F * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 - 4 * X)) = F - 6 • (F * X ^ 1) + 7 • (F * X ^ 2) + 6 • (F * X ^ 3) - 8 • (F * X ^ 4) by simp only [nsmul_eq_mul]; ring,
    show ((1 + 2 * X) * (1 - 2 * X + 3 * X ^ 2 - 4 * X ^ 3) : ℚ⟦X⟧) = C 1 - C 1 * X ^ 2 + C 2 * X ^ 3 - C 8 * X ^ 4 by simp only [map_one, map_ofNat]; ring]
  ext n
  simp only [map_sub, map_add, map_nsmul]
  simp only [coeff_mul_X_pow', coeff_C, coeff_mk, F, nsmul_eq_mul]
  by_cases hn : 5 ≤ n
  · have h := hrec n hn; simp (disch := omega) only [if_pos, if_neg]; norm_num <;> linarith
  · interval_cases n <;> norm_num <;> norm_cast
