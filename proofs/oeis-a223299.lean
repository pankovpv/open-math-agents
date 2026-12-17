import OMAStatements.S_oeis_a223299
import Mathlib.Tactic

open OMA.S_oeis_a223299 PowerSeries

private def cnt (n : ℕ) (r : Row) := (grids n r).length

private lemma sr (rs : List Row) (u v w : Row → ℕ) (h : ∀ r ∈ rs, u r + 12 * v r = 11 * w r) :
    (rs.map u).sum + 12 * (rs.map v).sum = 11 * (rs.map w).sum := by
  simpa only [List.sum_map_add, List.sum_map_mul_left] using
    congrArg List.sum (List.map_congr_left h)

-- Each oriented edge has 6, 9, or 12 possible successors. The sum of their
-- degrees is eleven times its degree minus twelve, as checked on all 36 rows.
set_option maxRecDepth 8192 in
private lemma rr (n : ℕ) (r : Row) (hr : r ∈ rows) :
    cnt (n + 2) r + 12 * cnt n r = 11 * cnt (n + 1) r := by
  induction n generalizing r with
  | zero =>
    have t : rows.all (fun r => decide (cnt 2 r + 12 * cnt 0 r = 11 * cnt 1 r)) = true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp t r hr)
  | succ n ih =>
    have st : ∀ m r, cnt (m + 1) r = ((after r).map (cnt m)).sum := fun m r => by
      simp [cnt, grids, List.length_flatMap]; rfl
    rw [st (n + 2), st n, st (n + 1)]
    exact sr _ _ _ _ fun s hs => ih s (List.mem_filter.mp hs).1

set_option maxRecDepth 8192 in
private lemma ini : a 0 = 0 ∧ a 1 = 36 ∧ a 2 = 324 := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a223299.main := by
  have rc : ∀ n, a (n + 3) + 12 * a (n + 1) = 11 * a (n + 2) := fun n => by
    have tot : ∀ m, a (m + 1) = (rows.map (cnt m)).sum := fun m => by
      simp [a, List.length_flatMap]; rfl
    rw [tot (n + 2), tot n, tot (n + 1)]; exact sr _ _ _ _ (rr n)
  refine ⟨rc, ?_, fun n => ?_⟩
  · let F := mk fun n => (a n : ℚ)
    have h : F - C (11 : ℚ) * (F * X) + C (12 : ℚ) * ((F * X) * X) =
        C (36 : ℚ) * X - C (72 : ℚ) * X ^ 2 := by
      ext k; rcases k with _ | _ | _ | j
      · norm_num [F, coeff_C_mul, coeff_succ_mul_X, coeff_X, coeff_X_pow, coeff_zero_eq_constantCoeff, ini.1]
      · norm_num [F, coeff_C_mul, coeff_succ_mul_X, coeff_X, coeff_X_pow, coeff_zero_eq_constantCoeff, ini.1, ini.2.1]
      · norm_num [F, coeff_C_mul, coeff_succ_mul_X, coeff_X, coeff_X_pow, coeff_zero_eq_constantCoeff, ini.1, ini.2.1, ini.2.2]
      · have hr : (a (j + 3) : ℚ) + 12 * a (j + 1) = 11 * a (j + 2) := by exact_mod_cast rc j
        simp [F, coeff_C_mul, coeff_succ_mul_X, coeff_X_pow]; linarith
    change (1 - 11 * X + 12 * X ^ 2) * F = _
    simp only [map_ofNat] at h; linear_combination h
  · have hs : Real.sqrt 73 ^ 2 = 73 := Real.sq_sqrt (by norm_num)
    have hp : Real.sqrt 73 ≠ 0 := by positivity
    induction n using Nat.twoStepInduction with
    | zero => rw [ini.2.1]; unfold closedValue; norm_num; field_simp; ring
    | one => rw [ini.2.2]; unfold closedValue; norm_num; field_simp; nlinarith [congrArg (· * Real.sqrt 73) hs]
    | more n ih0 ih1 =>
      have hr : (a (n + 3) : ℝ) + 12 * a (n + 1) = 11 * a (n + 2) := by exact_mod_cast rc n
      have pr : ∀ z : ℝ, z ^ 2 + 12 = 11 * z → z ^ (n + 3) + 12 * z ^ (n + 1) = 11 * z ^ (n + 2) :=
        fun z hz => by
          simp only [show n + 3 = (n + 1) + 2 by omega, show n + 2 = (n + 1) + 1 by omega, pow_add, pow_one]
          linear_combination (z ^ n * z) * hz
      have cr : closedValue (n + 3) + 12 * closedValue (n + 1) = 11 * closedValue (n + 2) := by
        unfold closedValue
        linear_combination (3 / Real.sqrt 73 * (Real.sqrt 73 - 1)) * pr ((11 - Real.sqrt 73) / 2) (by nlinarith) +
          (3 / Real.sqrt 73 * (Real.sqrt 73 + 1)) * pr ((11 + Real.sqrt 73) / 2) (by nlinarith)
      linarith
