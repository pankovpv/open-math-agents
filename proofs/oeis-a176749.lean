import OMAStatements.S_oeis_a176749

open OMA.S_oeis_a176749 PowerSeries

private lemma llen : ∀ n : ℕ, (aList n).length = n + 1
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by simp [aList, llen (n + 1)]

private lemma lget (n i : ℕ) (hi : i ≤ n) : (aList n).getD i 0 = a i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ n ih =>
    rcases hi.lt_or_eq with hs | rfl
    · rcases n with _ | n
      · obtain rfl : i = 0 := by omega
        rfl
      · simp_all [aList, llen]
    · rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a176749.main := fun n hn => by
  by_cases hs : n < 5
  · interval_cases n <;> decide +kernel
  let A : ℤ⟦X⟧ := mk a
  have hq : A = 1 + C 2 * X + X * A ^ 2 + X ^ 2 * (C (-1) * mk 1) := by
    ext k; rcases k with _ | _ | k
    · simp [A, a, aList]
    · simp [coeff_X_pow_mul', coeff_succ_X_mul, A, a, aList] <;> rfl
    · simp only [map_add, coeff_C_mul, coeff_X, coeff_one, coeff_succ_X_mul, coeff_X_pow_mul', A, coeff_mk]
      simp [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * a j)]
      have hc : a (k + 2) = ∑ p ∈ Finset.range (k + 2), a p * a (k + 1 - p) - 1 := by
        rw [a, aList]; simp only [List.getD_append_right, llen, le_refl, Nat.sub_self, List.getD_cons_zero, add_left_inj, sub_left_inj]
        exact Finset.sum_congr rfl fun p hp => by rw [lget _ _ (by simp at hp; omega), lget _ _ (by omega)]
      linear_combination hc
  let B : ℤ⟦X⟧ := (1 - X) - C 2 * X * (1 - X) * A
  let G : ℤ⟦X⟧ := C 1 + C (-6) * X ^ 1 + C 1 * X ^ 2 + C 16 * X ^ 3 + C (-12) * X ^ 4
  have hsq : B ^ 2 = G := by
    simp only [B, G, map_one, map_neg, map_ofNat] at hq ⊢
    linear_combination (-4 * X * (1 - X) ^ 2) * hq + (-4 * X ^ 3 * (1 - X) * -1) * mk_one_mul_one_sub_eq_one ℤ
  have dm (f g : ℤ⟦X⟧) : d⁄dX ℤ (f * g) = f * d⁄dX ℤ g + g * d⁄dX ℤ f := by simpa only [smul_eq_mul] using (derivative ℤ).leibniz f g
  have dB : d⁄dX ℤ B = -1 - 2 * (1 - 2 * X) * A - 2 * X * (1 - X) * d⁄dX ℤ A := by
    simp only [B, map_sub, Derivation.map_one_eq_zero, derivative_X, dm, derivative_C]; simp only [map_ofNat]; ring
  have dG : d⁄dX ℤ G = -6 + 2 * X + 48 * X ^ 2 + -48 * X ^ 3 := by
    simp only [G, map_add, derivative_X, dm, derivative_C, derivative_pow]; norm_num; ring
  let P : ℤ⟦X⟧ := C 1 * X ^ 1 + C (-6) * X ^ 2 + C 1 * X ^ 3 + C 16 * X ^ 4 + C (-12) * X ^ 5
  let Q : ℤ⟦X⟧ := C 1 * X ^ 0 + C (-4) * X ^ 1 + C 5 * X ^ 2 + C (-4) * X ^ 3
  let R : ℤ⟦X⟧ := C 1 * X ^ 0 + C 2 * X ^ 1 + C (-10) * X ^ 2 + C 6 * X ^ 3
  have hd : P * d⁄dX ℤ A + Q * A = R := by
    have h := congrArg (d⁄dX ℤ) hsq; rw [derivative_pow, dB, dG] at h
    apply mul_left_cancel₀ (show (4 : ℤ⟦X⟧) * (1 - X) ≠ 0 from fun h => by simpa [map_ofNat] using congrArg constantCoeff h)
    simp only [P, Q, R, B, G, map_one, map_neg, map_ofNat, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h hsq ⊢
    linear_combination (-(1 - X - 2 * X * (1 - X) * A)) * h + 2 * (-1 - 2 * (1 - 2 * X) * A - 2 * X * (1 - X) * d⁄dX ℤ A) * hsq
  have h := congrArg (coeff n) hd
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  simp only [P, Q, R, add_mul, mul_assoc, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_derivative, A, coeff_mk] at h
  simp [coeff_X] at h ⊢; linear_combination h
