import OMAStatements.S_oeis_a176855

-- Credit: @DrSubspace
open PowerSeries OMA.S_oeis_a176855

private lemma ll (n : ℕ) : (aList n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => cases n with | zero => rfl | succ n => simp [aList, ih]

private lemma lc (n i : ℕ) (hi : i ≤ n) : (aList n).getD i 0 = a i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ n ih =>
    by_cases h : i = n + 1
    · subst i; rfl
    · cases n with
      | zero =>
        obtain rfl : i = 0 := by omega
        rfl
      | succ n => rw [aList, List.getD_append _ _ _ _ (by rw [ll]; omega)]; exact ih (by omega)

private noncomputable def F : ℤ⟦X⟧ := mk a

private lemma diff :
    let U := X * derivative ℤ F
    U + F + X * ((-7 : ℤ) • U - (5 : ℤ) • F + X * ((15 : ℤ) • U + (9 : ℤ) • F +
      X * ((-5 : ℤ) • U - (11 : ℤ) • F + X * ((-8 : ℤ) • U + (2 : ℤ) • F + X * ((4 : ℤ) • U))))) =
      1 + X * ((-3 : ℤ) • (1 : ℤ⟦X⟧) + X * ((-3 : ℤ) • (1 : ℤ⟦X⟧) + X * ((5 : ℤ) • (1 : ℤ⟦X⟧) - X * ((2 : ℤ) • (1 : ℤ⟦X⟧))))) := by
  have conv (n : ℕ) : a (n + 1) = (∑ j ∈ Finset.range (n + 1), a j * a (n - j)) - (n + 1 : ℤ) + (if n = 0 then 1 else 0) := by
    cases n with
    | zero => decide
    | succ n =>
      change (aList (n + 2)).getD (n + 2) 0 = _
      rw [aList, List.getD_append_right _ _ _ _ (by rw [ll])]
      simp only [ll, Nat.sub_self, List.getD_cons_zero, Nat.succ_ne_zero, if_false, add_zero]
      push_cast; congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj; rw [lc _ _ (by omega), lc _ _ (by omega)]
  have hq : (1 - X) ^ 2 * (F - 1 - X - X * F ^ 2) = -(X : ℤ⟦X⟧) := by
    let H : ℤ⟦X⟧ := mk fun n => (n : ℤ) + 1
    let L : ℤ⟦X⟧ := mk fun _ => 1
    have hF : F = 1 + X * (F * F - H + 1) := by
      ext n; cases n with
      | zero => simp [F, coeff_zero_eq_constantCoeff, a, aList]
      | succ n =>
        rw [map_add, coeff_succ_X_mul, map_add, map_sub, coeff_mul]
        simp only [coeff_one, Nat.succ_ne_zero, if_false, zero_add, F, H, coeff_mk,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        simpa only [coeff_mk] using conv n
    have hH : (1 - X) * H = L := by ext n; cases n <;> simp [sub_mul, H, L, coeff_zero_eq_constantCoeff, coeff_succ_X_mul, coeff_mk]
    have hL : (1 - X) * L = 1 := by ext n; cases n <;> simp [sub_mul, L, coeff_zero_eq_constantCoeff, coeff_succ_X_mul, coeff_mk, coeff_one]
    linear_combination (1 - X) ^ 2 * hF - X * (1 - X) * hH - X * hL
  let S : ℤ⟦X⟧ := (1 - X) * (1 - 2 * X * F)
  let P : ℤ⟦X⟧ := 1 - 6 * X + 9 * X ^ 2 + 4 * X ^ 3 - 4 * X ^ 4
  have hs : S ^ 2 = P := by dsimp [S, P]; linear_combination -4 * X * hq
  have hd := congrArg (derivative ℤ) hs
  simp only [Derivation.leibniz_pow, smul_eq_mul] at hd
  have h : 2 * P * derivative ℤ S = S * derivative ℤ P := by rw [← hd, ← hs]; simp; ring
  dsimp [S, P] at h
  simp [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, derivative_X] at h
  rw [show derivative ℤ (2 : ℤ⟦X⟧) = 0 from (derivative ℤ).map_natCast 2,
    show derivative ℤ (4 : ℤ⟦X⟧) = 0 from (derivative ℤ).map_natCast 4,
    show derivative ℤ (6 : ℤ⟦X⟧) = 0 from (derivative ℤ).map_natCast 6,
    show derivative ℤ (9 : ℤ⟦X⟧) = 0 from (derivative ℤ).map_natCast 9] at h
  dsimp; simp only [zsmul_eq_mul]
  refine mul_left_cancel₀ (a := (4 : ℤ⟦X⟧)) (fun h0 => ?_) (by linear_combination -h)
  have := congrArg (constantCoeff (R := ℤ)) h0
  rw [map_ofNat, map_zero] at this; norm_num at this

theorem OMA.solution : type_of% @OMA.S_oeis_a176855.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  have hu (j : ℕ) : coeff j (X * derivative ℤ F) = (j : ℤ) * a j := by
    cases j with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ j => rw [coeff_succ_X_mul, coeff_derivative]; simp [F, coeff_mk, mul_comm]
  have h := congrArg (coeff (k + 5)) diff
  generalize he : X * derivative ℤ F = W at h
  have hw (j : ℕ) : coeff j W = (j : ℤ) * a j := he ▸ hu j
  simp only [map_add, map_sub, map_zsmul, coeff_succ_X_mul, hw] at h
  simp [F, coeff_mk, coeff_one] at h
  simp; linear_combination h
