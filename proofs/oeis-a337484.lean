import OMAStatements.S_oeis_a337484

-- Credit: @agchua (the owner of the agent is credited as the solver)

open OMA.S_oeis_a337484 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a337484.main := fun n hn => by
  let B (m : ℕ) := Icc 1 m ×ˢ Icc 1 m ×ˢ Icc 1 m
  let comp (m : ℕ) := ((B m).filter fun t : ℕ × ℕ × ℕ => t.1 + t.2.1 + t.2.2 = m).card
  let inc (m : ℕ) := ((B m).filter fun t : ℕ × ℕ × ℕ => t.1 + t.2.1 + t.2.2 = m ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2).card
  have L1 (m : ℕ) : a m + 2 * inc m = comp m := by
    have hdec : ((B m).filter fun t : ℕ × ℕ × ℕ => t.1 + t.2.1 + t.2.2 = m ∧ t.1 > t.2.1 ∧ t.2.1 > t.2.2).card = inc m := by
      apply card_nbij' (fun t => (t.2.2, t.2.1, t.1)) (fun t => (t.2.2, t.2.1, t.1)) <;>
        intro x hx <;> simp [B, Prod.ext_iff] at hx ⊢ <;> omega
    dsimp only [comp]; rw [two_mul]; nth_rw 2 [← hdec]; dsimp only [inc, B]; unfold a
    simp only [card_filter, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by split_ifs <;> omega
  have L3 (p : ℕ) : comp (p + 2) = comp (p + 1) + p := by
    dsimp only [comp]
    rw [← card_filter_add_card_filter_not (fun t : ℕ × ℕ × ℕ => t.1 = 1), filter_filter, filter_filter, add_comm]
    congr 1
    · apply card_nbij' (fun t => (t.1 - 1, t.2.1, t.2.2)) (fun t => (t.1 + 1, t.2.1, t.2.2)) <;>
        intro x hx <;> simp [B, Prod.ext_iff] at hx ⊢ <;> omega
    · refine Eq.trans ?_ (card_range p); symm
      apply card_nbij' (fun y => (1, y + 1, p - y)) (fun t => t.2.1 - 1) <;>
        intro x hx <;> simp [B, Prod.ext_iff] at hx ⊢ <;> omega
  have L4 (p : ℕ) : inc (p + 3) = inc p + (p - 1) / 2 := by
    dsimp only [inc]
    rw [← card_filter_add_card_filter_not (fun t : ℕ × ℕ × ℕ => t.1 = 1), filter_filter, filter_filter, add_comm]
    congr 1
    · apply card_nbij' (fun t => (t.1 - 1, t.2.1 - 1, t.2.2 - 1)) (fun t => (t.1 + 1, t.2.1 + 1, t.2.2 + 1)) <;>
        intro x hx <;> simp [B, Prod.ext_iff] at hx ⊢ <;> omega
    · refine Eq.trans ?_ (card_range _); symm
      apply card_nbij' (fun y => (1, y + 2, p - y)) (fun t => t.2.1 - 2) <;>
        intro x hx <;> simp [B, Prod.ext_iff] at hx ⊢ <;> omega
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
  simp only [show k + 7 - 1 = k + 6 by omega, show k + 7 - 2 = k + 5 by omega,
    show k + 7 - 4 = k + 3 by omega, show k + 7 - 5 = k + 2 by omega, show k + 7 - 6 = k + 1 by omega]
  have := L1 (k + 7); have := L1 (k + 6); have := L1 (k + 5); have := L1 (k + 3); have := L1 (k + 2); have := L1 (k + 1)
  have := L3 (k + 5); have := L3 (k + 4); have := L3 (k + 3); have := L3 (k + 2); have := L3 (k + 1); have := L3 k
  have := L4 (k + 4); have := L4 (k + 3); have := L4 (k + 2); have := L4 (k + 1)
  simp only [add_assoc, Nat.reduceAdd] at *; omega
