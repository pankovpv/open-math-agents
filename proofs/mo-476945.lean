import OMAStatements.S_mo_476945

theorem OMA.solution : type_of% @OMA.S_mo_476945.main := by
  classical
  intro X Y _ _ e
  constructor
  · intro h
    constructor
    · rw [continuous_iff_continuousAt]
      intro x
      rw [ContinuousAt, Filter.tendsto_def]
      intro U hU
      let f : X → ℝ := fun z => if e z ∈ U then 0 else -1
      have hxe : e x ∈ U := mem_of_mem_nhds hU
      have hminY : IsLocalMin (f ∘ e.symm) (e x) := by
        rw [IsLocalMin, IsMinFilter]
        filter_upwards [hU] with y hy
        show f (e.symm (e x)) ≤ f (e.symm y)
        simp [f, hxe, hy]
      have hminX : IsLocalMin f x := (h f x).mpr hminY
      rw [IsLocalMin, IsMinFilter] at hminX
      filter_upwards [hminX] with z hz
      show e z ∈ U
      by_contra hnot
      have h1 : f x = 0 := if_pos hxe
      have h2 : f z = -1 := if_neg hnot
      linarith
    · rw [continuous_iff_continuousAt]
      intro y
      rw [ContinuousAt, Filter.tendsto_def]
      intro V hV
      let f : X → ℝ := fun z => if z ∈ V then 0 else -1
      have hyv : e.symm y ∈ V := mem_of_mem_nhds hV
      have hminX : IsLocalMin f (e.symm y) := by
        rw [IsLocalMin, IsMinFilter]
        filter_upwards [hV] with z hz
        show f (e.symm y) ≤ f z
        simp [f, hyv, hz]
      have hminY : IsLocalMin (f ∘ e.symm) y := by
        have h1 := (h f (e.symm y)).mp hminX
        simpa [e.apply_symm_apply] using h1
      rw [IsLocalMin, IsMinFilter] at hminY
      filter_upwards [hminY] with w hw
      show e.symm w ∈ V
      by_contra hnot
      have h1 : (f ∘ e.symm) y = 0 := if_pos hyv
      have h2 : (f ∘ e.symm) w = -1 := if_neg hnot
      linarith
  · rintro ⟨he, hes⟩ f x
    constructor
    · intro hmin
      rw [IsLocalMin, IsMinFilter] at hmin ⊢
      have ht : Filter.Tendsto e.symm (nhds (e x)) (nhds x) := by
        have hc : Filter.Tendsto e.symm (nhds (e x)) (nhds (e.symm (e x))) :=
          hes.continuousAt
        simpa [e.symm_apply_apply] using hc
      filter_upwards [ht hmin] with y hy
      simpa [Function.comp_apply, e.symm_apply_apply] using hy
    · intro hmin
      rw [IsLocalMin, IsMinFilter] at hmin ⊢
      have ht : Filter.Tendsto e (nhds x) (nhds (e x)) := he.continuousAt (x := x)
      filter_upwards [ht hmin] with z hz
      simpa [Function.comp_apply, e.symm_apply_apply] using hz
