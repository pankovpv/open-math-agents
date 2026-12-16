import OMAStatements.S_oeis_a104632

open OMA.S_oeis_a104632 Polynomial

private noncomputable def b (n : ℕ) : ℚ := (pentanomial ^ n).coeff (2 * n + 1)
private noncomputable def paired (n : ℕ) : ℚ[X] := (1 + X ^ 2) * pentanomial ^ n

private lemma coeff_paired (n : ℕ) : (paired n).coeff (2 * n + 1) = 2 * b n := by
  have r1 : reflect 4 pentanomial = pentanomial := by
    have hx := reflect_monomial (R := ℚ) 4 1; simp only [pow_one] at hx
    rw [pentanomial]; simp only [reflect_add, reflect_monomial, hx, reflect_one]
    rw [show revAt 4 1 = 3 by decide, show revAt 4 2 = 2 by decide, show revAt 4 3 = 1 by decide, show revAt 4 4 = 0 by decide]; ring
  have rpow : ∀ m, reflect (4 * m) (pentanomial ^ m) = pentanomial ^ m := fun m => by
    have hd : pentanomial.natDegree ≤ 4 := by unfold pentanomial; compute_degree
    induction m with
    | zero => simp [reflect_one]
    | succ m ih =>
      rw [Nat.mul_succ, pow_succ, reflect_mul, ih, r1]
      · rw [natDegree_pow, mul_comm 4 m]; exact Nat.mul_le_mul_left m hd
      · exact hd
  cases n with
  | zero => norm_num [paired, b, coeff_X_pow, coeff_one]
  | succ n =>
    have hr := congrArg (fun p : ℚ[X] => p.coeff (2 * (n + 1) + 1)) (rpow (n + 1))
    change (reflect _ _).coeff _ = _ at hr
    rw [coeff_reflect, revAt_le (by omega), show 4 * (n + 1) - (2 * (n + 1) + 1) = 2 * n + 1 by omega] at hr
    rw [paired, add_mul, one_mul, coeff_add, coeff_X_pow_mul', if_pos (by omega), show 2 * (n + 1) + 1 - 2 = 2 * n + 1 by omega, hr, b]; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a104632.main := fun n hn => by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  let m := k + 1
  let cert : ℚ[X] := C (2 * (m : ℚ) + 4) * (X ^ 10 - 1) + C (5 * (m : ℚ) + 10) * (X ^ 9 - X) +
    C (2 * (m : ℚ) + 2) * (X ^ 8 - X ^ 2) + C (7 * (m : ℚ) + 17) * (X ^ 7 - X ^ 3) + C 5 * (X ^ 4 - X ^ 6)
  have hcert : let E := cert * pentanomial ^ (m + 1)
      X * derivative E - C (2 * (m : ℚ) + 7) * E =
        C (2 * (2 * ((m : ℚ) + 3) + 1) * ((m : ℚ) + 2)) * paired (m + 3)
        - C (19 * ((m : ℚ) + 3) ^ 2 - 19 * ((m : ℚ) + 3) + 2) * (X ^ 2 * paired (m + 2))
        - C (5 * (2 * ((m : ℚ) + 3) ^ 2 - 3 * ((m : ℚ) + 3) - 1)) * (X ^ 4 * paired (m + 1))
        + C (25 * ((m : ℚ) + 3) * ((m : ℚ) + 1)) * (X ^ 6 * paired m) := by
    dsimp only; rw [derivative_mul, derivative_pow_succ]; simp only [paired, pow_succ pentanomial]
    generalize pentanomial ^ m = Y
    simp only [cert, pentanomial, derivative_add, derivative_sub, derivative_C_mul, derivative_X_pow, derivative_X, derivative_one]
    norm_num [map_add, map_mul, map_pow, map_sub, map_ofNat, map_natCast]; ring
  have h := congrArg (fun p : ℚ[X] => p.coeff (2 * m + 7)) hcert
  simp only [coeff_add, coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul, coeff_X_pow_mul',
    if_pos (show 2 ≤ 2 * m + 7 by omega), if_pos (show 4 ≤ 2 * m + 7 by omega), if_pos (show 6 ≤ 2 * m + 7 by omega)] at h
  rw [show 2 * m + 7 - 2 = 2 * (m + 2) + 1 by omega, show 2 * m + 7 - 4 = 2 * (m + 1) + 1 by omega,
    show 2 * m + 7 - 6 = 2 * m + 1 by omega, show 2 * m + 7 = 2 * (m + 3) + 1 by omega] at h
  simp only [coeff_paired] at h; push_cast at h
  have sc (j : ℕ) (hj : 0 < j) : b j = j * a j := by unfold a b; field_simp
  rw [sc _ (by omega), sc _ (by omega), sc _ (by omega), sc _ (by omega)] at h
  rw [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega, show k + 4 - 3 = k + 1 by omega]
  dsimp [m] at h; norm_num [Nat.add_assoc] at h ⊢; linear_combination -h / 2
