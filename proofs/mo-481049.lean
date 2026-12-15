import OMAStatements.S_mo_481049

open OMA.S_mo_481049 Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_481049.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro Ω _ μ B s t hs ht h
    rw [covariance_const_mul_left, covariance_const_mul_right, h]
    rcases le_total s t with hst | hts
    · rw [min_eq_right (inv_anti₀ hs hst), min_eq_left hst]; field_simp
    · rw [min_eq_left (inv_anti₀ ht hts), min_eq_right hts]; field_simp
  · intro W T rate hT
    refine ⟨fun h t ht => ?_, fun h s hs hST => ?_⟩
    · have ht0 : 0 < t := (inv_pos.2 hT).trans_le ht
      have H := mul_le_mul_of_nonneg_left (h t⁻¹ (inv_pos.2 ht0) (by simpa using inv_anti₀ (inv_pos.2 hT) ht)) ht0.le
      rwa [show t * (rate * t⁻¹) = rate by field_simp] at H
    · have H := mul_le_mul_of_nonneg_left (h s⁻¹ (inv_anti₀ hs hST)) hs.le
      rwa [inv_inv, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul, mul_comm s rate] at H
  · intro k a hk ha
    let F u := exp (-u) * (u ^ k - a ^ k)
    let pl u := k * (exp (-u) * u ^ (k - 1))
    let g u := exp (-u) * u ^ k - a ^ k * exp (-u)
    have hsub : Ioi a ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi ha.le
    have hExp : IntegrableOn (fun u : ℝ => exp (-u)) (Ioi a) := by
      simpa using (GammaIntegral_convergent (s := 1) zero_lt_one).mono_set hsub
    have hg1 : IntegrableOn (fun u : ℝ => exp (-u) * u ^ k) (Ioi a) := by
      simpa using (GammaIntegral_convergent (s := k + 1) (by linarith)).mono_set hsub
    have hg : IntegrableOn g (Ioi a) := hg1.sub (hExp.const_mul _)
    have hp : IntegrableOn pl (Ioi a) := ((GammaIntegral_convergent hk).mono_set hsub).const_mul k
    have hDer (u : ℝ) (hu : u ∈ Ici a) : HasDerivAt F (pl u - g u) u := by
      have h := (((hasDerivAt_id u).neg.exp).mul ((hasDerivAt_rpow_const (p := k) (Or.inl (ha.trans_le hu).ne')).sub_const (a ^ k)))
      convert h using 1 <;> first | rfl | (dsimp [pl, g]; ring)
    have ht : Tendsto F atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => exp (-u) * u ^ k) atTop (𝓝 0) := by
        simpa [mul_comm] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k 1 zero_lt_one
      have h2 := tendsto_const_nhds (x := a ^ k) |>.mul (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
      simpa [F, mul_sub, mul_comm (a ^ k)] using h1.sub h2
    have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hDer (hp.sub hg) ht
    rw [show (∫ u in Ioi a, pl u - g u) = (∫ u in Ioi a, pl u) - ∫ u in Ioi a, g u from integral_sub hp hg,
      show F a = 0 by simp [F], sub_zero, sub_eq_zero] at hI
    have hcongr : ∫ u in Ioi a, tiltedKernel k a u = ∫ u in Ioi a, g u :=
      setIntegral_congr_fun measurableSet_Ioi fun u hu => by
        dsimp [tiltedKernel, g]; rw [div_rpow ha.le (ha.trans hu).le]
        field_simp [(rpow_pos_of_pos (ha.trans hu) k).ne']
    rw [hcongr, ← hI, integral_const_mul, Gamma_add_one hk.ne']
    have := (Gamma_pos_of_pos hk).ne'
    field_simp
