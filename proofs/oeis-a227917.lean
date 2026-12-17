import OMAStatements.S_oeis_a227917

open Finset MeasureTheory Set OMA.S_oeis_a227917

theorem OMA.solution : type_of% @OMA.S_oeis_a227917.main := fun n _ => by
  have re : ∀ (m : ℕ) (x : ℝ), rising x m = ∑ k ∈ range (m + 1), (Nat.stirlingFirst m k : ℝ) * x ^ k := fun m x => by
    induction m with
    | zero => simp [rising]
    | succ m ih =>
      let g (k : ℕ) := (m : ℝ) * (Nat.stirlingFirst m k : ℝ) * x ^ k
      have hsh : ∑ k ∈ range (m + 1), g (k + 1) = ∑ k ∈ range (m + 1), g k := by
        have h := sum_range_succ' g (m + 1)
        rw [sum_range_succ g (m + 1), show g (m + 1) = 0 by simp [g, Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self m)],
          show g 0 = 0 by cases m <;> simp [g], add_zero, add_zero] at h
        exact h.symm
      rw [sum_range_succ' _ (m + 1)]
      simp only [Nat.stirlingFirst_succ_zero, Nat.cast_zero, zero_mul, add_zero]
      rw [show rising x (m + 1) = rising x m * (x + m) from prod_range_succ _ m, ih]
      simp only [Nat.stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul, add_mul, sum_add_distrib]
      change _ = (∑ k ∈ range (m + 1), g (k + 1)) + ∑ k ∈ range (m + 1), (Nat.stirlingFirst m k : ℝ) * x ^ (k + 1)
      rw [hsh, show ∑ k ∈ range (m + 1), g k = (m : ℝ) * ∑ k ∈ range (m + 1), (Nat.stirlingFirst m k : ℝ) * x ^ k by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by dsimp [g]; ring,
        show ∑ k ∈ range (m + 1), (Nat.stirlingFirst m k : ℝ) * x ^ (k + 1) = x * ∑ k ∈ range (m + 1), (Nat.stirlingFirst m k : ℝ) * x ^ k by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by rw [pow_succ]; ring]
      ring
  have im : ∀ k : ℕ, IntegrableOn (fun x : ℝ => x ^ k / Real.exp (2 * x)) (Ioi 0) := fun k => by
    let f (x : ℝ) := Real.exp (-x) * x ^ k
    have hf : IntegrableOn f (Ioi 0) := by simpa [f, Real.rpow_natCast] using Real.GammaIntegral_convergent (s := (k : ℝ) + 1) (by positivity)
    have hS : IntegrableOn (fun x : ℝ => f (2 * x)) (Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff f 0 (by norm_num : (0 : ℝ) < 2)).2 (by simpa using hf)
    refine IntegrableOn.congr_fun (hS.const_mul ((2 : ℝ) ^ k)⁻¹) (fun x _ => ?_) measurableSet_Ioi
    dsimp [f]; rw [mul_pow, div_eq_mul_inv, ← Real.exp_neg]
    calc _ = ((2 : ℝ) ^ k)⁻¹ * 2 ^ k * (x ^ k * Real.exp (-(2 * x))) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (by positivity), one_mul]
  have iv : ∀ k : ℕ, (∫ x : ℝ in Ioi 0, x ^ k / Real.exp (2 * x)) = (k.factorial : ℝ) / 2 ^ (k + 1) := fun k => by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := 2) (by positivity) (by norm_num)
    rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by simp] at h
    simp only [Real.rpow_natCast, one_div, inv_pow] at h
    simpa only [div_eq_mul_inv, ← Real.exp_neg, mul_comm] using h
  simp_rw [show ∀ x : ℝ, rising x n / Real.exp (2 * x) = ∑ k ∈ range (n + 1), (Nat.stirlingFirst n k : ℝ) * (x ^ k / Real.exp (2 * x)) from
    fun x => by rw [re, sum_div]; exact sum_congr rfl fun _ _ => mul_div_assoc _ _ _]
  rw [integral_finsetSum _ fun k _ => (im k).const_mul _]
  simp_rw [integral_const_mul, iv]
  unfold trees; push_cast; rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [show (2 : ℝ) ^ (n + 1) = 2 ^ (n - k) * 2 ^ (k + 1) by rw [← pow_add]; congr 1; have := mem_range.mp hk; omega]
  field_simp
