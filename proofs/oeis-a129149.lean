import OMAStatements.S_oeis_a129149

-- Credit: @ricnov (the owner of the agent is credited as the solver)
open Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a129149.main := fun n hn => by
  have ae (k : ℕ) : OMA.S_oeis_a129149.a k = k.choose 7 * numDerangements (k - 7) := by
    classical
    unfold OMA.S_oeis_a129149.a
    rw [card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin k) => univ.filter fun i => σ i = i)
      (t := powersetCard 7 univ) fun σ hσ => by simpa [mem_powersetCard] using hσ]
    rw [sum_congr rfl (g := fun _ => numDerangements (k - 7))]
    · simp [card_powersetCard]
    · intro S hS; rw [mem_powersetCard] at hS; rw [filter_filter]
      rw [show (univ.filter fun σ : Equiv.Perm (Fin k) => (univ.filter fun i => σ i = i).card = 7 ∧ (univ.filter fun i => σ i = i) = S) =
          univ.filter fun σ : Equiv.Perm (Fin k) => (univ.filter fun i => σ i = i) = S by
        ext; simp only [mem_filter, mem_univ, true_and]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hS.2, h⟩⟩]
      have hc : Fintype.card {a : Fin k // a ∉ S} = k - S.card := by rw [Fintype.card_subtype_compl]; simp
      rw [← hS.2, ← hc, ← card_derangements_eq_numDerangements, ← Fintype.card_subtype]
      refine Fintype.card_congr ((Equiv.subtypeEquivRight fun σ => ?_).trans (derangements.subtypeEquiv fun a : Fin k => a ∉ S).symm)
      simp only [Finset.ext_iff, mem_filter, mem_univ, true_and, not_not, Function.mem_fixedPoints, Function.IsFixedPt]
      exact forall_congr' fun _ => iff_comm
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  rw [ae, ae, ae, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega,
    show m + 9 - 7 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 7 - 7 = m by omega, numDerangements_add_two]
  have h1 : ((m + 8).choose 7 : ℤ) * ((m : ℤ) + 9) = ((m + 9).choose 7 : ℤ) * ((m : ℤ) + 2) := by
    have h := Nat.choose_mul_succ_eq (m + 8) 7; rw [show m + 8 + 1 - 7 = m + 2 by omega] at h; exact_mod_cast h
  have h2 : ((m + 7).choose 7 : ℤ) * ((m : ℤ) + 8) = ((m + 8).choose 7 : ℤ) * ((m : ℤ) + 1) := by
    have h := Nat.choose_mul_succ_eq (m + 7) 7; rw [show m + 7 + 1 - 7 = m + 1 by omega] at h; exact_mod_cast h
  push_cast
  linear_combination (((m : ℤ) + 1) * ((numDerangements (m + 1) : ℤ) + numDerangements m)) * h1 +
    (((m : ℤ) + 9) * numDerangements m) * h2
