import OMAStatements.S_oeis_a133710

open OMA.S_oeis_a133710 PowerSeries

private noncomputable def B (d : ℕ) : ℚ⟦X⟧ := mk fun n => ((d + n).choose d : ℚ)

theorem OMA.solution : type_of% @OMA.S_oeis_a133710.main := by
  have fin_eq (m l : ℕ) : (∑ i : Fin l, if (i : ℕ) = 0 then 0 else (Nat.stirlingSecond l i : ℤ) * T m i) =
      ∑ i ∈ Finset.range l, if i = 0 then 0 else (Nat.stirlingSecond l i : ℤ) * T m i :=
    Fin.sum_univ_eq_sum_range (fun i => if i = 0 then 0 else (Nat.stirlingSecond l i : ℤ) * T m i) l
  have T1 (m : ℕ) : T m 1 = 1 := by rw [T]; simp
  have T2 (m : ℕ) : T m 2 = ((m + 2).choose m : ℤ) - 3 := by
    rw [T, if_neg (by norm_num), fin_eq, Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
      if_pos rfl, if_neg (by norm_num), T1, show 2 ^ (2 - 0) + m - 2 = m + 2 by omega, show 2 ^ (2 - 1) + m - 2 = m by omega,
      Nat.choose_self, show Nat.choose 2 0 = 1 by decide, show Nat.choose 2 1 = 2 by decide, show Nat.stirlingSecond 2 1 = 1 by decide]
    push_cast; ring
  have T3 (m : ℕ) : T m 3 = ((m + 6).choose m : ℤ) - 6 * ((m + 2).choose m : ℤ) + 11 := by
    rw [T, if_neg (by norm_num), fin_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      if_pos rfl, if_neg (by norm_num), if_neg (by norm_num), T1, T2,
      show 2 ^ (3 - 0) + m - 2 = m + 6 by omega, show 2 ^ (3 - 1) + m - 2 = m + 2 by omega, show 2 ^ (3 - 2) + m - 2 = m by omega,
      Nat.choose_self, show Nat.choose 3 0 = 1 by decide, show Nat.choose 3 1 = 3 by decide, show Nat.choose 3 2 = 3 by decide,
      show Nat.stirlingSecond 3 1 = 1 by decide, show Nat.stirlingSecond 3 2 = 3 by decide]
    push_cast; ring
  have cB (d n : ℕ) : coeff n (B d) = ((n + d).choose n : ℚ) := by rw [B, coeff_mk, Nat.add_comm d n, Nat.choose_symm_add]
  let A : ℚ⟦X⟧ := mk fun n => if n = 0 then 0 else (a n : ℚ)
  have cA (n : ℕ) : coeff n A = if n = 0 then 0 else (a n : ℚ) := coeff_mk _ _
  have ser : A = B 6 - C 6 * B 2 + C 11 * B 0 - C 6 := by
    ext n; by_cases hn : n = 0
    · subst n; simp only [map_sub, map_add, coeff_C_mul, coeff_C, cA, cB]; norm_num
    · simp [cA, hn, cB, coeff_C_mul, coeff_C_of_ne_zero hn, a, T3]
  have gf : A * (1 - X) ^ 7 = X ^ 2 * (3 + 14 * X - 51 * X ^ 2 + 60 * X ^ 3 - 31 * X ^ 4 + 6 * X ^ 5) := by
    have bm (d : ℕ) : B d * (1 - X) ^ (d + 1) = 1 := mk_add_choose_mul_one_sub_pow_eq_one ..
    rw [ser]; simp only [map_ofNat]
    linear_combination bm 6 - 6 * (1 - X) ^ 4 * bm 2 + 11 * (1 - X) ^ 6 * bm 0
  refine ⟨fun n hn => ?_, gf⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show A * (1 - X) ^ 7 = A - A * X ^ 1 * C 7 + A * X ^ 2 * C 21 - A * X ^ 3 * C 35 +
      A * X ^ 4 * C 35 - A * X ^ 5 * C 21 + A * X ^ 6 * C 7 - A * X ^ 7 by simp only [map_ofNat]; ring,
    show (X ^ 2 * (3 + 14 * X - 51 * X ^ 2 + 60 * X ^ 3 - 31 * X ^ 4 + 6 * X ^ 5) : ℚ⟦X⟧) =
      X ^ 2 * C 3 + X ^ 3 * C 14 - X ^ 4 * C 51 + X ^ 5 * C 60 - X ^ 6 * C 31 + X ^ 7 * C 6 by simp only [map_ofNat]; ring] at gf
  have h := congrArg (coeff (j + 8)) gf
  simp (disch := omega) only [map_add, map_sub, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, cA,
    if_pos, if_neg, Nat.add_sub_assoc, Nat.reduceSub, zero_mul, add_zero, sub_zero] at h
  simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub]
  exact_mod_cast (show (a (j + 8) : ℚ) = 7 * a (j + 7) - 21 * a (j + 6) + 35 * a (j + 5) -
    35 * a (j + 4) + 21 * a (j + 3) - 7 * a (j + 2) + a (j + 1) by linarith only [h])
