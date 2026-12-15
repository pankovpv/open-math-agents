import OMAStatements.S_mo_64314

open MeasureTheory Filter Topology OMA.S_mo_64314 Real

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_64314.main) := by
  intro H
  let a (n : ℕ) : ℝ := √(2 * π * (n + 1) + π / 2)
  let b (n : ℕ) : ℝ := √(2 * π * (n + 1) - π / 2)
  have hb (n : ℕ) : 0 ≤ 2 * π * (n + 1) - π / 2 := by nlinarith [pi_pos, Nat.cast_nonneg (α := ℝ) n]
  have hgap : Tendsto (fun n => a n - b n) atTop (𝓝 0) := by
    have ha : Tendsto a atTop atTop := tendsto_atTop_mono
      (fun n => Real.sqrt_le_sqrt (by nlinarith [pi_gt_three, Nat.cast_nonneg (α := ℝ) n]))
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero (fun n => by
      linarith [Real.sqrt_le_sqrt (show 2 * π * (n + 1) - π / 2 ≤ 2 * π * (n + 1) + π / 2 by linarith [pi_pos])])
      (fun n => ?_) ((tendsto_const_nhds (x := π)).div_atTop ha)
    have hp : 0 < a n := Real.sqrt_pos.2 (by positivity)
    have h0 : 0 ≤ b n := Real.sqrt_nonneg _
    have hsq : a n ^ 2 - b n ^ 2 = π := by rw [sq_sqrt (by positivity), sq_sqrt (hb n)]; ring
    have hab : b n ≤ a n := Real.sqrt_le_sqrt (by linarith [pi_pos])
    rw [le_div_iff₀ hp]; nlinarith
  have hconv t : Tendsto (fun n => charFun (Measure.dirac (a n)) t - charFun (Measure.dirac (b n)) t)
      atTop (𝓝 ((fun _ => (0 : ℂ)) t)) := by
    have hc : Tendsto (fun n => Complex.exp (↑t * (↑(a n) - ↑(b n)) * Complex.I) - 1) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        ((show Continuous fun u : ℝ => Complex.exp (↑t * ↑u * Complex.I) - 1 by fun_prop).tendsto 0).comp hgap
    refine squeeze_zero_norm (fun n => le_of_eq ?_) (by simpa using hc.norm)
    rw [charFun_apply_real, charFun_apply_real, integral_dirac, integral_dirac]
    have : Complex.exp (↑t * ↑(a n) * Complex.I) - Complex.exp (↑t * ↑(b n) * Complex.I) =
        Complex.exp (↑(t * b n) * Complex.I) * (Complex.exp (↑t * (↑(a n) - ↑(b n)) * Complex.I) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2 <;> push_cast <;> ring
    rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  obtain ⟨P, N, _, _, hf, hw⟩ := H (fun n => Measure.dirac (a n)) (fun n => Measure.dirac (b n))
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => 0) hconv continuousAt_const
  let g : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨fun x => sin (x ^ 2), by fun_prop⟩ 2 fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      linarith [abs_sub (sin (x ^ 2)) (sin (y ^ 2)), abs_sin_le_one (x ^ 2), abs_sin_le_one (y ^ 2)]
  have h2 := hw g
  rw [Measure.ext_of_charFun (funext fun t => sub_eq_zero.1 (hf t))] at h2
  simp only [integral_dirac, sub_self] at h2
  have hv n : g (a n) - g (b n) = 2 := by
    simp only [g, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk, a, b]
    rw [sq_sqrt (by positivity), sq_sqrt (hb n),
      show 2 * π * (n + 1) + π / 2 = π / 2 + ((n + 1 : ℕ) : ℝ) * (2 * π) by push_cast; ring,
      show 2 * π * (n + 1) - π / 2 = -(π / 2) + ((n + 1 : ℕ) : ℝ) * (2 * π) by push_cast; ring,
      sin_add_nat_mul_two_pi, sin_add_nat_mul_two_pi, sin_neg, sin_pi_div_two]
    norm_num
  simp only [hv] at h2
  have := tendsto_nhds_unique h2 tendsto_const_nhds
  norm_num at this
