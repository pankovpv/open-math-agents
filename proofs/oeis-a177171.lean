import OMAStatements.S_oeis_a177171

open OMA.S_oeis_a177171 PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a177171.main := fun n hn => by
  by_cases hs : n < 5
  · interval_cases n <;> decide +kernel
  let A : ℤ⟦X⟧ := mk a
  let T : ℤ⟦X⟧ := mk fun _ => -2
  have hq : A = 1 + C 8 * X + X * A ^ 2 + X ^ 2 * T := by
    ext k; rcases k with _ | _ | k
    · simp [A, a]
    · simp [coeff_X_pow_mul', coeff_succ_X_mul, A, a] <;> rfl
    · simp only [map_add, coeff_C_mul, coeff_X, coeff_one, coeff_succ_X_mul, coeff_X_pow_mul', A, T, coeff_mk]
      simp [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * a j)]
      have hc : a (k + 2) = (∑ p ∈ range (k + 2), a p * a (k + 1 - p)) - 2 := by
        conv_lhs => rw [a]
        rw [sum_add_distrib, Fin.sum_univ_eq_sum_range (fun j => a j * a (k + 1 - j)) (k + 2)]
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]; ring
      linear_combination hc
  have hT : (1 - X) ^ 2 * T = C (-2) + C 2 * X := by
    rw [show (1 - X) ^ 2 * T = T - C 2 * (X * T) + X ^ 2 * T by rw [map_ofNat]; ring]
    ext (_ | _ | k) <;> simp only [T, map_add, map_sub, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow_mul', coeff_succ_X_mul, coeff_zero_X_mul, coeff_mk] <;> norm_num <;> ring
  let B : ℤ⟦X⟧ := (1 - X) - C 2 * X * (1 - X) * A
  let G : ℤ⟦X⟧ := C 1 + C (-6) * X ^ 1 + C (-23) * X ^ 2 + C 68 * X ^ 3 + C (-40) * X ^ 4
  have hsq : B ^ 2 = G := by
    simp only [B, G, map_zero, map_one, map_neg, map_ofNat] at hq hT ⊢
    linear_combination (-4 * X * (1 - X) ^ 2) * hq + (-4 * X ^ 3) * hT
  have dm (f g : ℤ⟦X⟧) : d⁄dX ℤ (f * g) = f * d⁄dX ℤ g + g * d⁄dX ℤ f := by simpa only [smul_eq_mul] using (derivative ℤ).leibniz f g
  have dB : d⁄dX ℤ B = -1 - 2 * (1 - 2 * X) * A - 2 * X * (1 - X) * d⁄dX ℤ A := by
    simp only [B, map_sub, Derivation.map_one_eq_zero, derivative_X, dm, derivative_C]; simp only [map_ofNat]; ring
  have dG : d⁄dX ℤ G = (-6 : ℤ⟦X⟧) + (-46 : ℤ⟦X⟧) * X ^ 1 + (204 : ℤ⟦X⟧) * X ^ 2 + (-160 : ℤ⟦X⟧) * X ^ 3 := by
    simp only [G, map_add, derivative_X, dm, derivative_C, derivative_pow]; norm_num; ring
  let P : ℤ⟦X⟧ := C 1 * X ^ 1 + C (-6) * X ^ 2 + C (-23) * X ^ 3 + C 68 * X ^ 4 + C (-40) * X ^ 5
  let Q : ℤ⟦X⟧ := C 1 * X ^ 0 + C (-4) * X ^ 1 + C 5 * X ^ 2 + C (-6) * X ^ 3
  let R : ℤ⟦X⟧ := C 1 * X ^ 0 + C 14 * X ^ 1 + C (-37) * X ^ 2 + C 20 * X ^ 3
  have hd : P * d⁄dX ℤ A + Q * A = R := by
    have h := congrArg (d⁄dX ℤ) hsq; rw [derivative_pow, dB, dG] at h
    apply mul_left_cancel₀ (show ((4 : ℤ⟦X⟧) * (1 - X)) ≠ 0 from fun h => by simpa [map_ofNat] using congrArg constantCoeff h)
    simp only [P, Q, R, B, G, map_one, map_neg, map_ofNat, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h hsq ⊢
    linear_combination (-(1 - X - 2 * X * (1 - X) * A)) * h + 2 * (-1 - 2 * (1 - 2 * X) * A - 2 * X * (1 - X) * d⁄dX ℤ A) * hsq
  have h := congrArg (coeff n) hd
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  simp only [P, Q, R, add_mul, mul_assoc, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_derivative, A, coeff_mk] at h
  simp [coeff_X] at h ⊢; linear_combination h
