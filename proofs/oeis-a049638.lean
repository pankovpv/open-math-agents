import OMAStatements.S_oeis_a049638
import Mathlib

open PowerSeries OMA.S_oeis_a049638 in
theorem OMA.solution : type_of% @OMA.S_oeis_a049638.main := by
  have key (n : ℕ) (h : 1 ≤ n) : a (n + 1) =
      a n + 4 - (if (n + 1) % 2 = 0 then 2 else 0) - (if (n + 1) % 3 = 0 then 1 else 0) := by
    have hr : (∑ j ∈ Finset.range 5, if 1 < Nat.gcd (n + 1) j then (1 : ℤ) else 0) =
        1 + (if (n + 1) % 2 = 0 then 2 else 0) + (if (n + 1) % 3 = 0 then 1 else 0) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      rw [Nat.gcd_comm (n + 1) 2, Nat.gcd_rec 2, Nat.gcd_comm (n + 1) 3, Nat.gcd_rec 3,
        Nat.gcd_comm (n + 1) 4, Nat.gcd_rec 4]
      simp only [Nat.gcd_zero_right, Nat.gcd_one_right, show 1 < n + 1 by omega, ↓reduceIte]
      rw [← Nat.mod_mod_of_dvd (n + 1) (show 2 ∣ 12 by decide),
        ← Nat.mod_mod_of_dvd (n + 1) (show 3 ∣ 12 by decide),
        ← Nat.mod_mod_of_dvd (n + 1) (show 4 ∣ 12 by decide)]
      have : (n + 1) % 12 < 12 := Nat.mod_lt _ (by decide)
      interval_cases (n + 1) % 12 <;> decide
    simp only [a, T, Finset.sum_range_succ _ (n + 1)]; push_cast; linarith
  have cX (f : ℕ → ℚ) (c : ℚ) (n k : ℕ) : coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
    rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow', coeff_mk]; split_ifs <;> simp
  rw [show (2 * ((1 + X) * (1 + X + X ^ 2) * (X - 1) ^ 2) - X * (-7 - 9 * X - 5 * X ^ 2
        + 2 * X ^ 3 + 3 * X ^ 4) : ℚ⟦X⟧) =
        C 2 * X ^ 0 + C 7 * X ^ 1 + C 7 * X ^ 2 + C 3 * X ^ 3 - C 2 * X ^ 4 - C 1 * X ^ 5 by simp only [map_one, map_ofNat]; ring,
    show ((1 + X) * (1 + X + X ^ 2) * (X - 1) ^ 2 : ℚ⟦X⟧) =
        C 1 * X ^ 0 - C 1 * X ^ 2 - C 1 * X ^ 3 + C 1 * X ^ 5 by simp only [map_one]; ring]
  ext n
  simp only [mul_add, mul_sub, map_add, map_sub, cX, coeff_C_mul_X_pow]
  rcases Nat.lt_or_ge n 6 with h | h
  · have v : a 0 = 2 ∧ a 1 = 7 ∧ a 2 = 9 ∧ a 3 = 12 ∧ a 4 = 14 ∧ a 5 = 18 := by decide
    interval_cases n <;> simp [v] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have h1 := key (m + 5) (by omega); have h2 := key (m + 4) (by omega)
    have h3 := key (m + 2) (by omega); have h4 := key (m + 1) (by omega)
    simp only [add_assoc, Nat.reduceAdd] at h1 h2 h3 h4
    have : a (m + 6) - a (m + 4) - a (m + 3) + a (m + 1) = 0 := by split_ifs at h1 h2 h3 h4 <;> omega
    qify at this
    simp only [↓reduceIte, Nat.reduceLeDiff, Nat.reduceSubDiff, Nat.reduceEqDiff]
    linarith
