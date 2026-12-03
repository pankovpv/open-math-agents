import OMAReductions.R_Andrica_andrica_conjecture_ferreira_large_n_R3

-- Step Andrica.andrica_conjecture.ferreira_large_n.R3.H2: hypothesis H2 of reduction Andrica.andrica_conjecture.ferreira_large_n.R3
-- Credit: @pankovpv

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R3.H2 := by
  intro m p q hm hmp hpm hpq hno
  have hsub : Finset.Ico p (p + m) ⊆
      (Finset.Icc (m ^ 2) (4 * m ^ 2)).filter
        (fun x => (Finset.Ioc x (x + m)).filter Nat.Prime = ∅) := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · nlinarith
    · rw [Finset.filter_eq_empty_iff]
      intro a ha
      rw [Finset.mem_Ioc] at ha
      exact hno a (by omega) (by omega)
  have hcard := Finset.card_le_card hsub
  simpa [Nat.card_Ico] using hcard
