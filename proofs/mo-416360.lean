import OMAStatements.S_mo_416360
import Mathlib

open OMA.S_mo_416360 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_416360.main := by
  intro n K hK
  have poly_RS : ∀ {ι : Type} (t : Finset ι) (P : ι → MvPolynomial (Fin n) ℂ) (S : ι → ℝ),
      RungeStein {z : Point n | ∀ i ∈ t, ‖eval z (P i)‖ < S i} := fun t P S =>
    ⟨by rw [show {z : Point n | ∀ i ∈ t, ‖eval z (P i)‖ < S i} = ⋂ i ∈ t, {z : Point n | ‖eval z (P i)‖ < S i}
            by ext z; simp]
        exact isOpen_biInter_finset fun i _ => isOpen_lt (continuous_eval (P i)).norm continuous_const,
     fun L hLU hL z hz i hi => by
       by_cases hLe : L.Nonempty
       · obtain ⟨x0, hx0, hmax⟩ := hL.exists_isMaxOn hLe (continuous_eval (P i)).norm.continuousOn
         exact (hz (P i) _ fun x hx => hmax hx).trans_lt (hLU hx0 i hi)
       · have h1 := hz 1 0 (by simp [Set.not_nonempty_iff_eq_empty.1 hLe]); norm_num at h1⟩
  refine ⟨fun hKh V hV hKV => ?_, fun h => Set.Subset.antisymm (fun z hz => by_contra fun hzK => ?_)
    fun x hx _ _ h => h x hx⟩
  · obtain ⟨R0, hR0⟩ := hK.isBounded.subset_ball (0 : Point n)
    set R := max R0 1
    have hR : K ⊆ Metric.ball 0 R := hR0.trans (Metric.ball_subset_ball (le_max_left _ _))
    set L := Metric.closedBall (0 : Point n) R \ V
    have sep : ∀ w : L, ∃ (p : MvPolynomial (Fin n) ℂ) (r : ℝ), (∀ x ∈ K, ‖eval x p‖ ≤ r) ∧ r < ‖eval (w : Point n) p‖ := by
      intro w
      have hwK : (w : Point n) ∉ hull K := by rw [hKh]; exact fun hw => w.2.2 (hKV hw)
      simp only [hull, Set.mem_ofPred_eq, not_forall, not_le] at hwK
      obtain ⟨p, r, h1, h2⟩ := hwK; exact ⟨p, r, h1, h2⟩
    choose p r hp hr using sep
    let s : L → ℝ := fun w => (r w + ‖eval (w : Point n) (p w)‖) / 2
    obtain ⟨t, ht⟩ := ((isCompact_closedBall (0 : Point n) R).diff hV).elim_finite_subcover
      (fun w : L => {z : Point n | s w < ‖eval z (p w)‖})
      (fun w => isOpen_lt continuous_const (continuous_eval (p w)).norm)
      fun w hw => Set.mem_iUnion.2 ⟨⟨w, hw⟩, by show s ⟨w, hw⟩ < _; simp only [s]; linarith [hr ⟨w, hw⟩]⟩
    have h1 := poly_RS (Finset.univ : Finset (Fin n)) X (fun _ => R)
    have h2 := poly_RS t p s
    refine ⟨_ ∩ _, ⟨h1.1.inter h2.1, fun L' hL' hLc z hz =>
      ⟨h1.2 L' (hL'.trans Set.inter_subset_left) hLc hz, h2.2 L' (hL'.trans Set.inter_subset_right) hLc hz⟩⟩,
      fun x hx => ⟨fun j _ => by
        rw [eval_X]; exact (norm_le_pi_norm x j).trans_lt (by simpa [Metric.mem_ball] using hR hx),
        fun w _ => by simp only [s]; linarith [hp w x hx, hr w]⟩, ?_⟩
    rintro z ⟨hz1, hz2⟩; by_contra hzV
    have hzL : z ∈ L := ⟨by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_right _ _))).2 fun j =>
        (show ‖z j‖ < R by simpa [eval_X] using hz1 j (Finset.mem_univ _)).le, hzV⟩
    obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.1 (ht hzL)
    exact (hz2 w hw).not_ge (le_of_lt hzw)
  · obtain ⟨U, hU, hKU, hUV⟩ := h ({z}ᶜ) isOpen_compl_singleton fun x hx => by rintro rfl; exact hzK hx
    exact hUV (hU.2 K hKU hK hz) rfl
