import OMAStatements.S_oeis_a266617
import Mathlib

open OMA.S_oeis_a266617 Finset PowerSeries

namespace OMA.Rule41

private theorem bg (t : ℕ) (i : ℤ) (h : i < -(t : ℤ) ∨ (t : ℤ) < i) :
    cell 41 t i = decide (t % 2 = 1) := by
  induction t generalizing i with
  | zero => simp [cell, show i ≠ 0 by omega]
  | succ t ih =>
    simp only [cell, ih (i - 1) (by omega), ih i (by omega), ih (i + 1) (by omega)]
    by_cases hp : t % 2 = 1
    · simp [hp, show (t + 1) % 2 ≠ 1 by omega, ruleOut]; decide
    · simp [hp, show (t + 1) % 2 = 1 by omega, ruleOut]

private theorem shift (t : ℕ) (i : ℤ) : cell 41 (t + 4) i = cell 41 t (i - 4) := by
  induction t generalizing i with
  | zero =>
    by_cases h : -4 ≤ i ∧ i ≤ 4
    · obtain ⟨h1, h2⟩ := h; interval_cases i <;> decide
    · rw [bg 4 i (by omega)]; simp [cell, show i - 4 ≠ 0 by omega]
  | succ t ih =>
    show ruleOut 41 _ _ _ = ruleOut 41 _ _ _
    rw [ih, ih, ih, show i - 1 - 4 = i - 4 - 1 by omega, show i + 1 - 4 = i - 4 + 1 by omega]

private def off (t : ℕ) : ℤ := (2 * t + 1 : ℤ) - onCount 41 t

private theorem offStep (t : ℕ) : off (t + 4) = off t + if t % 2 = 1 then 0 else 8 := by
  have hp : onCount 41 (t + 4) = (if t % 2 = 1 then 8 else 0) + onCount 41 t := by
    unfold onCount
    rw [show 2 * (t + 4) + 1 = 8 + (2 * t + 1) by omega, sum_range_add]
    congr 1
    · trans ∑ _ ∈ range 8, if t % 2 = 1 then 1 else 0
      · exact sum_congr rfl fun j hj => by have := mem_range.mp hj; rw [shift, bg _ _ (by push_cast; omega)]; simp
      · by_cases h : t % 2 = 1 <;> simp [h]
    · exact sum_congr rfl fun j _ => by rw [shift, show ((8 + j : ℕ) : ℤ) - (t + 4 : ℕ) - 4 = (j : ℤ) - t by push_cast; ring]
  simp only [off, hp, Nat.cast_add]; by_cases h : t % 2 = 1 <;> simp [h] <;> ring

private theorem recur (n : ℕ) (hn : 6 ≤ n) : (off n : ℚ) = off (n - 2) + off (n - 4) - off (n - 6) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  have h := offStep (k + 2); have g := offStep k
  simp only [show (k + 2) % 2 = k % 2 by omega, show k + 2 + 4 = k + 6 by omega] at h
  exact_mod_cast (show off (k + 6) = off (k + 4) + off (k + 2) - off k by linarith only [h, g])

end OMA.Rule41

open OMA.Rule41 in
theorem OMA.solution : type_of% @OMA.S_oeis_a266617.main := by
  have diff (n : ℕ) : a (n + 1) = a n + off (n + 1) := sum_range_succ ..
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
    have h := recur (k + 7) (by omega)
    simp only [Nat.reduceSubDiff, add_tsub_cancel_right] at h ⊢
    have hr : off (k + 7) = off (k + 5) + off (k + 3) - off (k + 1) := by exact_mod_cast h
    have e0 := diff k; have e2 := diff (k + 2); have e4 := diff (k + 4); have e6 := diff (k + 6)
    exact_mod_cast (show a (k + 7) = a (k + 6) + a (k + 5) - a (k + 4) + a (k + 3) - a (k + 2) - a (k + 1) + a k by
      linarith only [hr, e0, e2, e4, e6])
  have htf : PowerSeries.mk (fun n => (a n : ℚ)) * (1 - X) = PowerSeries.mk (fun n => (off n : ℚ)) := by
    rw [mul_sub, mul_one, ← pow_one (X : ℚ⟦X⟧)]
    ext n; simp only [map_sub, coeff_mul_X_pow', coeff_mk]
    cases n with
    | zero => norm_num [a, off]
    | succ n => simp only [Nat.le_add_left, if_true, Nat.add_one_sub_one]; exact_mod_cast (show a (n + 1) - a n = off (n + 1) by rw [diff]; ring)
  rw [show ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2) : ℚ⟦X⟧) = (1 - X) * (1 - X ^ 2 - X ^ 4 + X ^ 6) by ring,
    ← mul_assoc, htf]
  have ho : off 0 = 0 ∧ off 1 = 3 ∧ off 2 = 3 ∧ off 3 = 4 ∧ off 4 = 8 ∧ off 5 = 3 := by decide
  ext n
  rcases n with _ | _ | _ | _ | _ | _ | n <;>
    simp [mul_sub, mul_add, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C, ← map_ofNat C, coeff_X, ho]
  all_goals try ring
  have h := recur (6 + n) (by omega)
  simp only [show 6 + n - 2 = 4 + n by omega, show 6 + n - 4 = 2 + n by omega, show 6 + n - 6 = n by omega] at h
  linarith
