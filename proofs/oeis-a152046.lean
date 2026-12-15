import OMAStatements.S_oeis_a152046

open Complex Finset Polynomial OMA.S_oeis_a152046

private lemma jac3 : ∀ n : ℕ, (3 : ℂ) * (jacobsthal n : ℂ) = 2 ^ n - (-1) ^ n
  | 0 => by simp [jacobsthal]
  | 1 => by norm_num [jacobsthal]
  | n + 2 => by
    have h1 := jac3 n; have h2 := jac3 (n + 1)
    rw [jacobsthal]; push_cast; linear_combination h2 + 2 * h1

theorem OMA.solution : type_of% @OMA.S_oeis_a152046.main := by
  intro n hn
  let ζ : ℂ := exp (2 * (Real.pi : ℂ) * I / n)
  have hprim : IsPrimitiveRoot ζ n := isPrimitiveRoot_exp n (by omega)
  apply ofReal_injective
  have hR : ∏ k ∈ range n, (2 + ζ ^ k) = 2 ^ n - (-1) ^ n := by
    have e := congrArg (eval (-2 : ℂ)) (X_pow_sub_C_eq_prod hprim (by omega) (one_pow n)).symm
    rw [eval_prod] at e
    simp only [eval_sub, eval_X, eval_C, eval_pow, mul_one] at e
    rw [show ∏ k ∈ range n, (2 + ζ ^ k) = ∏ k ∈ range n, (-1) * (-2 - ζ ^ k) from
      prod_congr rfl fun _ _ => by ring, prod_mul_distrib, prod_const, card_range, e,
      show (-2 : ℂ) ^ n = (-1) ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
    have hsq : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    linear_combination (2 : ℂ) ^ n * hsq
  rw [range_eq_Ico, prod_eq_prod_Ico_succ_bot (by omega)] at hR
  have hP : ∏ k ∈ Ico 1 n, (2 + ζ ^ k) = (jacobsthal n : ℂ) :=
    mul_left_cancel₀ (a := (3 : ℂ)) (by norm_num) (by rw [jac3 n, ← hR]; norm_num)
  have hfac k (hk : k ≤ n) :
      ((1 + 8 * Real.cos ((k : ℝ) * Real.pi / n) ^ 2 : ℝ) : ℂ) = (2 + ζ ^ k) * (2 + ζ ^ (n - k)) := by
    set θ : ℂ := (k : ℂ) * Real.pi / n
    have h1 : ζ ^ k = exp (2 * θ * I) := by rw [← exp_nat_mul]; congr 1; ring
    have h2 : ζ ^ (n - k) = exp (-(2 * θ) * I) := by
      have hm : ζ ^ (n - k) * ζ ^ k = 1 := by rw [← pow_add, Nat.sub_add_cancel hk, hprim.pow_eq_one]
      rw [eq_inv_of_mul_eq_one_left hm, h1, ← exp_neg]; congr 1; ring
    have h5 : exp (2 * θ * I) * exp (-(2 * θ) * I) = 1 := by rw [← exp_add]; convert exp_zero using 2; ring
    rw [show ((1 + 8 * Real.cos ((k : ℝ) * Real.pi / n) ^ 2 : ℝ) : ℂ) = 1 + 8 * Complex.cos θ ^ 2 by
      push_cast; ring, h1, h2]
    linear_combination (-2 : ℂ) * (two_cos (2 * θ)).symm - 4 * cos_two_mul θ - h5
  rw [ofReal_natCast, ← hP, a, ofReal_prod,
    prod_congr rfl fun k hk => hfac k (by rw [mem_Icc] at hk; omega), prod_mul_distrib]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [show (2 * (m' + 1) - 1) / 2 = m' by omega]
    rw [show 2 * (m' + 1) = 2 * m' + 2 by ring] at hprim ⊢
    have hsq : (ζ ^ (m' + 1)) ^ 2 = 1 := by
      rw [← pow_mul, show (m' + 1) * 2 = 2 * m' + 2 by ring, hprim.pow_eq_one]
    have hmid : ζ ^ (m' + 1) = -1 :=
      (sq_eq_one_iff.mp hsq).resolve_left (hprim.pow_ne_one_of_pos_of_lt (by omega) (by omega))
    have hpair : (∏ k ∈ Icc 1 m', (2 + ζ ^ k)) * (∏ k ∈ Icc 1 m', (2 + ζ ^ (2 * m' + 2 - k))) *
        (2 + ζ ^ (m' + 1)) = ∏ k ∈ Ico 1 (2 * m' + 2), (2 + ζ ^ k) := by
      rw [← Ico_add_one_right_eq_Icc, prod_Ico_reflect (fun k => 2 + ζ ^ k) 1 (by omega),
        show 2 * m' + 2 + 1 - (m' + 1) = m' + 2 by omega, show 2 * m' + 2 + 1 - 1 = 2 * m' + 2 by omega,
        ← prod_Ico_consecutive (fun k => 2 + ζ ^ k) (show 1 ≤ m' + 1 by omega) (show m' + 1 ≤ 2 * m' + 2 by omega),
        prod_eq_prod_Ico_succ_bot (show m' + 1 < 2 * m' + 2 by omega)]
      ring
    rw [← hpair, hmid]; norm_num
  · rw [show (2 * m + 1 - 1) / 2 = m by omega, ← Ico_add_one_right_eq_Icc,
      prod_Ico_reflect (fun k => 2 + ζ ^ k) 1 (by omega),
      show 2 * m + 1 + 1 - (m + 1) = m + 1 by omega, show 2 * m + 1 + 1 - 1 = 2 * m + 1 by omega,
      prod_Ico_consecutive (fun k => 2 + ζ ^ k) (by omega) (by omega)]
