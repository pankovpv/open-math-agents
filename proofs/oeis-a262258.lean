import OMAStatements.S_oeis_a262258
import Mathlib

open PowerSeries OMA.S_oeis_a262258 in
theorem OMA.solution : type_of% @OMA.S_oeis_a262258.main := by
  have ev k : a (2 * k + 4) = 2 ^ k * (k + 4) := by
    simp [a, show ∀ k j, (2 * k + j) / 2 = k + j / 2 by omega, show 2 * k + 4 ≠ 1 by omega, show 2 * k + 4 ≠ 2 by omega, pow_succ]; ring
  have od k : a (2 * k + 3) = 2 ^ k * (k + 2) := by
    simp [a, show ∀ k j, (2 * k + j) / 2 = k + j / 2 by omega, show 2 * k + 3 ≠ 1 by omega, show 2 * k + 3 ≠ 2 by omega, pow_succ]; ring
  have rc k : a (k + 7) = 4 * a (k + 5) - 4 * a (k + 3) := by
    obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
    · rw [show 2 * j + 7 = 2 * (j + 2) + 3 by ring, show 2 * j + 5 = 2 * (j + 1) + 3 by ring, od, od, od]; push_cast; ring
    · rw [show 2 * j + 1 + 7 = 2 * (j + 2) + 4 by ring, show 2 * j + 1 + 5 = 2 * (j + 1) + 4 by ring,
        show 2 * j + 1 + 3 = 2 * j + 4 by ring, ev, ev, ev]; push_cast; ring
  refine ⟨fun n hn ⟨j, hj⟩ => ?_, fun n hn ⟨j, hj⟩ => ?_, fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 4 := ⟨j - 2, by omega⟩
    rw [ev]; push_cast
    rw [show ((2 : ℝ) * k + 4) / 2 - 3 = (k : ℝ) - 1 by ring, Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_one]; ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 3 := ⟨j - 1, by omega⟩
    rw [od]; push_cast
    rw [show ((2 : ℝ) * k + 3 - 9) / 2 = (k : ℝ) - 3 by ring, Real.rpow_sub (by norm_num), Real.rpow_natCast]; norm_num; ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
    simpa using rc k
  · set F : ℚ⟦X⟧ := mk fun n => if n = 0 then 0 else a n
    rw [show F * (1 - 2 * X ^ 2) ^ 2 = F - C 4 * (F * X ^ 2) + C 4 * (F * X ^ 4) by simp only [map_ofNat]; ring,
      show (X * (1 + 2 * X - 2 * X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5) : ℚ⟦X⟧) =
        X ^ 1 + C 2 * X ^ 2 - C 2 * X ^ 3 - C 4 * X ^ 4 + C 2 * X ^ 5 + C 2 * X ^ 6 by simp only [map_ofNat]; ring]
    ext n
    simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, F, coeff_mk]
    rcases n with _ | _ | _ | _ | _ | _ | _ | n
    all_goals try (solve | norm_num [a])
    have := rc n; simp; linarith
