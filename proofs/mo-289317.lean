import OMAStatements.S_mo_289317

open OMA.S_mo_289317 Set Filter MeasureTheory ProbabilityTheory Topology

theorem OMA.solution : type_of% @OMA.S_mo_289317.main := by
  intro U Ω _ _ _ _ _ _ μ _ e ev _ S hS W hW
  have part2 : {i | 0 < ev i}.Infinite → ∀ t > 0, ∀ᵐ ω ∂μ, W t ω ∉ range S := by
    intro hinf t ht; classical
    let φ := hinf.natEmbedding
    let Y (n : ℕ) := normalizedCoordinate e ev W (φ n) t
    have hY : iIndepFun Y μ := (hW.independent_eval t).precomp φ.injective
    have hYm (n : ℕ) : Measurable (Y n) := by
      have h1 : Measurable (fun ω => inner ℝ (e (φ n)) (W t ω)) :=
        (continuous_const.inner continuous_id).measurable.comp (hW.measurable_eval t)
      show Measurable (fun ω => e.repr (W t ω) (φ n) / Real.sqrt (ev (φ n)))
      simp_rw [HilbertBasis.repr_apply_apply]
      exact h1.div_const _
    let A : Set ℝ := {x | 1 ≤ |x|}
    have hA : MeasurableSet A := measurableSet_le measurable_const continuous_abs.measurable
    let s (n : ℕ) := Y n ⁻¹' A
    have hsm (n : ℕ) : MeasurableSet (s n) := hYm n hA
    have hind : iIndepSet s μ := (iIndepSet_iff _ _).2 fun S' f H => hY.meas_biInter fun i hi =>
      MeasurableSpace.generateFrom_le (fun u hu => by rw [mem_singleton_iff.1 hu]; exact ⟨A, hA, rfl⟩) _ (H i hi)
    have hc (n : ℕ) : μ (s n) = gaussianReal 0 t A := by
      rw [← ((hW.coordinate_brownian (φ n) (φ n).2).hasLaw_eval t).map_eq, Measure.map_apply (hYm n) hA]
    have hpos : gaussianReal 0 t A ≠ 0 := fun h => by
      have h2 : volume (Ici (1 : ℝ)) = 0 :=
        measure_mono_null (fun x hx => le_trans (mem_Ici.1 hx) (le_abs_self x)) (gaussianReal_absolutelyContinuous' 0 ht.ne' h)
      simp at h2
    have hae : ∀ᵐ ω ∂μ, ω ∈ limsup s atTop := by
      rw [ae_iff]; exact (prob_compl_eq_zero_iff (MeasurableSet.measurableSet_limsup hsm)).2
        (measure_limsup_eq_one hsm hind (by simp_rw [hc]; exact ENNReal.tsum_const_eq_top_of_ne_zero hpos))
    filter_upwards [hae] with ω hω
    rintro ⟨x, hx⟩
    have hfreq : ∃ᶠ n in atTop, 1 ≤ |e.repr x (φ n)| :=
      (mem_limsup_iff_frequently_mem.1 hω).mono fun n hn => by
        have hne : Real.sqrt (ev (φ n)) ≠ 0 := by rw [Real.sqrt_ne_zero']; exact_mod_cast (φ n).2
        have heq : Y n ω = e.repr x (φ n) := by simp only [Y, normalizedCoordinate, ← hx, hS]; field_simp
        rwa [← heq]
    have ht0 : Tendsto (fun n => ‖inner ℝ (e (φ n)) x‖ ^ 2) atTop (𝓝 0) := by
      rw [← Nat.cofinite_eq_atTop]
      exact (Orthonormal.inner_products_summable x e.orthonormal).tendsto_cofinite_zero.comp
        (Subtype.val_injective.comp φ.injective).tendsto_cofinite
    obtain ⟨n, h1, h2⟩ := (hfreq.and_eventually (ht0.eventually (gt_mem_nhds one_pos))).exists
    rw [← HilbertBasis.repr_apply_apply, Real.norm_eq_abs] at h2; nlinarith
  refine ⟨⟨fun h => by_contra fun hinf => ?_, fun hfin => ?_⟩, part2⟩
  · obtain ⟨_, h4⟩ := (by filter_upwards [h, part2 hinf 1 one_pos] with ω h1 h2 using h2 (h1 1) : ∀ᵐ _ ∂μ, False).exists
    exact h4
  · filter_upwards [hW.zero_coordinates] with ω hω t; classical
    refine ⟨∑ j ∈ hfin.toFinset, (e.repr (W t ω) j / Real.sqrt (ev j)) • e j, e.repr.injective (lp.ext <| funext fun i => ?_)⟩
    rw [hS, HilbertBasis.repr_apply_apply e _ i, inner_sum]
    simp_rw [inner_smul_right, orthonormal_iff_ite.1 e.orthonormal i]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finite.mem_toFinset, mem_ofPred_eq]
    split_ifs with hi
    · have hne : Real.sqrt (ev i) ≠ 0 := by rw [Real.sqrt_ne_zero']; exact_mod_cast hi
      field_simp
    · rw [hω t i (by simpa [pos_iff_ne_zero] using hi)]
