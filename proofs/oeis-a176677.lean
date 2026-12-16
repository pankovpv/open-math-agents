import OMAStatements.S_oeis_a176677

-- Credit: @DrSubspace

open PowerSeries OMA.S_oeis_a176677 Finset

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
      · rw [aList, List.getD_append _ _ _ _ (by rw [llen]; omega)]; exact ih (by omega)
    · rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a176677.main := fun n hn => by
  have conv (n : ℕ) : a (n + 1) = (∑ j ∈ range (n + 1), a j * a (n - j)) - 1 + (if n = 0 then 1 else 0) := by
    cases n with
    | zero => decide
    | succ n =>
      change (aList (n + 2)).getD (n + 2) 0 = _
      rw [aList, List.getD_append_right _ _ _ _ (by rw [llen])]
      simp only [llen, Nat.sub_self, List.getD_cons_zero, Nat.succ_ne_zero, if_false, add_zero]
      congr 1; exact sum_congr rfl fun j hj => by rw [mem_range] at hj; rw [lget _ _ (by omega), lget _ _ (by omega)]
  let F : ℤ⟦X⟧ := mk a; let L : ℤ⟦X⟧ := mk fun _ => 1
  have hF : F = 1 + X * (F * F - L + 1) := by
    ext k; cases k with
    | zero => simp [F, coeff_zero_eq_constantCoeff, a, aList]
    | succ k =>
      rw [map_add, coeff_succ_X_mul, map_add, map_sub, coeff_mul]
      simp only [coeff_one, Nat.succ_ne_zero, if_false, zero_add, F, L, coeff_mk, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simpa only [coeff_mk] using conv k
  have hL : (1 - X) * L = 1 := by
    ext k; cases k with
    | zero => simp [sub_mul, L, coeff_zero_eq_constantCoeff]
    | succ k => simp [sub_mul, L, coeff_succ_X_mul, coeff_mk, coeff_one]
  have hq : (1 - X) * (F - 1 - X - X * F ^ 2) = -(X : ℤ⟦X⟧) := by linear_combination (1 - X) * hF - X * hL
  let S : ℤ⟦X⟧ := 1 - 2 * X * F; let P : ℤ⟦X⟧ := 1 - 5 * X + 4 * X ^ 2 + 4 * X ^ 3
  have hs : (1 - X) * S ^ 2 = P := by dsimp [S, P]; linear_combination -4 * X * hq
  have h : 2 * (1 - X) * P * derivative ℤ S = S * (P + (1 - X) * derivative ℤ P) := by
    rw [← congrArg (derivative ℤ) hs, ← hs]; simp [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul]; ring
  dsimp [S, P] at h
  simp [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, derivative_X] at h
  have d2 : derivative ℤ (2 : ℤ⟦X⟧) = 0 := (derivative ℤ).map_natCast 2
  have d4 : derivative ℤ (4 : ℤ⟦X⟧) = 0 := (derivative ℤ).map_natCast 4
  have d5 : derivative ℤ (5 : ℤ⟦X⟧) = 0 := (derivative ℤ).map_natCast 5
  rw [d2, d4, d5] at h
  have hd : let U := X * derivative ℤ F
      U + F + X * ((-6 : ℤ) • U - (4 : ℤ) • F + X * ((9 : ℤ) • U + (5 : ℤ) • F + X * ((-4 : ℤ) • F + X * ((-4 : ℤ) • U)))) =
      1 + X * ((-2 : ℤ) • (1 : ℤ⟦X⟧) + X * ((-2 : ℤ) • (1 : ℤ⟦X⟧) + X * ((2 : ℤ) • (1 : ℤ⟦X⟧)))) := by
    dsimp; simp only [zsmul_eq_mul]
    apply mul_left_cancel₀ (show (4 : ℤ⟦X⟧) ≠ 0 from fun h₀ => by have := congrArg (constantCoeff (R := ℤ)) h₀; rw [map_ofNat, map_zero] at this; norm_num at this)
    linear_combination -h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have hu (j : ℕ) : coeff j (X * derivative ℤ F) = (j : ℤ) * a j := by
    cases j with | zero => simp [coeff_zero_eq_constantCoeff] | succ j => rw [coeff_succ_X_mul, coeff_derivative]; simp [F, coeff_mk, mul_comm]
  have hc := congrArg (coeff (k + 4)) hd
  generalize he : X * derivative ℤ F = W at hc
  have hw (j : ℕ) : coeff j W = (j : ℤ) * a j := he ▸ hu j
  simp only [map_add, map_sub, map_zsmul, coeff_succ_X_mul, hw] at hc
  simp [F, coeff_mk, coeff_one, coeff_X] at hc; simp; linear_combination hc
