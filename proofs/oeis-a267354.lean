import OMAStatements.S_oeis_a267354

open OMA.S_oeis_a267354 PowerSeries

private lemma a_cl (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = ((2 * (-1 : ℚ) ^ n + 2) * (n : ℚ) - 3 * (-1 : ℚ) ^ n - 1) / 2 := by
  have riff (l c r : Bool) : ruleOut 123 l c r = true ↔ ¬((l = true ∧ c = true ∧ r = true) ∨ (¬l = true ∧ c = true ∧ ¬r = true)) := by
    cases l <;> cases c <;> cases r <;> decide
  have st : ∀ t, 1 ≤ t → ∀ i : ℤ, cell 123 t i = true ↔ (t % 2 = 0 ∧ (i = -1 ∨ i = 0 ∨ i = 1)) ∨ (t % 2 = 1 ∧ i ≠ 0) := fun t ht => by
    induction t, ht using Nat.le_induction with
    | base => intro i; rw [show (1 : ℕ) = 0 + 1 from rfl, cell, riff]; simp [cell]; omega
    | succ t ht ih => intro i; rw [cell, riff]; simp only [ih]; omega
  unfold a; rcases Nat.even_or_odd n with he | ho
  · have h2 : 2 ≤ n := by rcases he with ⟨k, rfl⟩; omega
    have hv : ((onCount 123 n : ℕ) : ℤ) = 3 := by
      unfold onCount; push_cast
      have v (j : ℕ) : (if cell 123 n ((j : ℤ) - n) = true then (1 : ℤ) else 0) =
          (if j = n - 1 then (1 : ℤ) else 0) + (if j = n then 1 else 0) + (if j = n + 1 then 1 else 0) := by
        simp [st n hn, Nat.even_iff.mp he]; split_ifs <;> omega
      simp [v, Finset.sum_add_distrib, show n - 1 < 2 * n + 1 by omega, show n < 2 * n + 1 by omega, show n + 1 < 2 * n + 1 by omega]
    rw [hv, he.neg_one_pow]; push_cast; ring
  · have hv : ((onCount 123 n : ℕ) : ℤ) = 2 * n := by
      unfold onCount; push_cast
      have v (j : ℕ) : (if cell 123 n ((j : ℤ) - n) = true then (1 : ℤ) else 0) = 1 - if j = n then (1 : ℤ) else 0 := by
        simp [st n hn, Nat.odd_iff.mp ho]; split_ifs <;> omega
      simp [v, Finset.sum_sub_distrib, show n < 2 * n + 1 by omega]
    rw [hv, ho.neg_one_pow]; push_cast; ring

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267354.main := by
  refine ⟨fun n hn => (a_cl n (by omega)).trans (by ring), fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simp only [show m + 5 - 2 = m + 3 by omega, show m + 5 - 4 = m + 1 by omega]
    rw [a_cl (m + 5) (by omega), a_cl (m + 3) (by omega), a_cl (m + 1) (by omega)]; push_cast; ring
  · have ct (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) : coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
      rw [← mul_assoc, mul_comm (mk f) (C c), mul_assoc, coeff_C_mul, coeff_mul_X_pow']; split_ifs <;> simp [coeff_mk]
    rw [show ((1 - X) ^ 2 * (1 + X) ^ 2 : ℚ⟦X⟧) = C 1 * X ^ 0 + C (-2) * X ^ 2 + C 1 * X ^ 4 by simp only [map_one, map_ofNat, map_neg]; ring,
      show (X * (1 + 2 * X - X ^ 2 + 2 * X ^ 3) : ℚ⟦X⟧) = C 1 * X ^ 1 + C 2 * X ^ 2 + C (-1) * X ^ 3 + C 2 * X ^ 4 by simp only [map_one, map_ofNat, map_neg]; ring]
    ext n; simp only [mul_add, map_add, ct, coeff_C_mul_X_pow]
    rcases n with _ | _ | _ | _ | _ | n
    rotate_right
    · simp [a_cl (n + 5) (by omega), a_cl (n + 3) (by omega), a_cl (n + 1) (by omega)]; ring
    all_goals simp [show (a 0 : ℚ) = 0 by norm_num [show a 0 = 0 by decide], a_cl] <;> norm_num
