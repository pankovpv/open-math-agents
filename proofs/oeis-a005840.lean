import OMAStatements.S_oeis_a005840

open OMA.S_oeis_a005840

private def idx : Fin 4 → Fin 4 → Fin 6 :=
  ![![0, 0, 1, 2], ![0, 0, 3, 4], ![1, 3, 0, 5], ![2, 4, 5, 0]]
private def pi1 : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
private def pi2 : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

private def G (b : Fin 6 → Bool) : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ b (idx i j) = true
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [show ∀ a b : Fin 4, idx b a = idx a b by decide]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def D (b : Fin 6 → Bool) : Prop := ∃ v : Fin 4, ∀ w : Fin 4, w ≠ v → b (idx v w) = true

private instance : DecidablePred D := fun _ => inferInstanceAs (Decidable (∃ v : Fin 4, ∀ w : Fin 4, w ≠ v → _))

private def condF (b : Fin 6 → Bool) (f : Fin 4 → Fin 4) : Prop :=
  ∀ i : Fin 4, (∀ j < i, f i ≠ f j ∧ b (idx (f i) (f j)) = true) ∨
    (∀ j < i, ¬ (f i ≠ f j ∧ b (idx (f i) (f j)) = true))

private instance (b : Fin 6 → Bool) (f : Fin 4 → Fin 4) : Decidable (condF b f) := by unfold condF; infer_instance

set_option maxRecDepth 100000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a005840.main) := by
  have hsurj : ∀ k : Fin 6, idx (pi1 k) (pi2 k) = k ∧ pi1 k ≠ pi2 k := by decide
  have hpi : ∀ i j : Fin 4, i ≠ j → (pi1 (idx i j) = i ∧ pi2 (idx i j) = j) ∨ (pi1 (idx i j) = j ∧ pi2 (idx i j) = i) := by decide
  have hDt : ∀ b : Fin 6 → Bool, D b → ∃ f : Equiv.Perm (Fin 4), condF b f := by decide +kernel
  have hcard : Fintype.card {b : Fin 6 → Bool // D b} = 23 := by decide
  have h20 : A285868 3 = 20 := by decide
  have hbij : Function.Bijective G := ⟨fun b b' h => funext fun k => by
      obtain ⟨hk, hne⟩ := hsurj k
      have e : (G b).Adj (pi1 k) (pi2 k) ↔ (G b').Adj (pi1 k) (pi2 k) := by rw [h]
      change (pi1 k ≠ pi2 k ∧ b (idx (pi1 k) (pi2 k)) = true) ↔ (pi1 k ≠ pi2 k ∧ b' (idx (pi1 k) (pi2 k)) = true) at e
      rw [hk] at e; cases hb : b k <;> cases hb' : b' k <;> simp_all,
    fun H => by
      classical
      refine ⟨fun k => decide (H.Adj (pi1 k) (pi2 k)), ?_⟩
      ext i j; change (i ≠ j ∧ decide (H.Adj (pi1 (idx i j)) (pi2 (idx i j))) = true) ↔ H.Adj i j
      rw [decide_eq_true_eq]
      refine ⟨fun ⟨hij, h⟩ => (hpi i j hij).elim (fun ⟨h1, h2⟩ => by rw [h1, h2] at h; exact h)
          (fun ⟨h1, h2⟩ => by rw [h1, h2] at h; exact h.symm),
        fun h => ⟨H.ne_of_adj h, (hpi i j (H.ne_of_adj h)).elim (fun ⟨h1, h2⟩ => by rw [h1, h2]; exact h)
          (fun ⟨h1, h2⟩ => by rw [h1, h2]; exact h.symm)⟩⟩⟩
  have hiff (b : Fin 6 → Bool) : (IsThreshold (G b) ∧ (G b).Connected) ↔ D b := by
    constructor
    · rintro ⟨⟨σ, hσ⟩, hc⟩
      have hall : ∀ w : Fin 4, w ≠ σ 3 → σ.symm w < 3 := fun w hw => by
        have h3 : σ.symm w ≠ 3 := fun h3 => hw (by rw [← h3, Equiv.apply_symm_apply])
        generalize σ.symm w = t at h3 ⊢; fin_cases t <;> simp_all
      rcases hσ 3 with hd | hi
      · exact ⟨σ 3, fun w hw => by have := (hd (σ.symm w) (hall w hw)).2; rwa [Equiv.apply_symm_apply] at this⟩
      · have h03 : σ 3 ≠ σ 0 := fun h => absurd (σ.injective h) (by decide)
        obtain ⟨p⟩ := hc.preconnected (σ 3) (σ 0)
        have hex : ∀ x y : Fin 4, (G b).Walk x y → x ≠ y → ∃ u, (G b).Adj x u := fun _ _ q hxy => by
          cases q with | nil => exact absurd rfl hxy | cons hu _ => exact ⟨_, hu⟩
        obtain ⟨u, hu⟩ := hex _ _ p h03
        have := hi (σ.symm u) (hall u (fun h => ((G b).ne_of_adj hu) h.symm))
        rw [Equiv.apply_symm_apply] at this; exact absurd hu this
    · intro hD
      obtain ⟨f, hc⟩ := hDt b hD
      obtain ⟨v, hv⟩ := hD
      have r : ∀ x : Fin 4, (G b).Reachable v x := fun x =>
        if hx : x = v then hx ▸ .rfl else SimpleGraph.Adj.reachable ⟨Ne.symm hx, hv x hx⟩
      exact ⟨⟨f, hc⟩, ⟨fun x y => (r x).symm.trans (r y)⟩⟩
  intro h
  have h4 : _ = A285868 3 := h 4 (by norm_num)
  rw [← Nat.card_congr ((Equiv.ofBijective G hbij).subtypeEquiv fun _ => Iff.rfl)] at h4
  change Nat.card {x // IsThreshold (G x) ∧ (G x).Connected} = _ at h4
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card, hcard, h20] at h4
  exact absurd h4 (by norm_num)
