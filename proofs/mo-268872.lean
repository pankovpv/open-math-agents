import OMAStatements.S_mo_268872
import Mathlib

open OMA.S_mo_268872 Finset

private def E6 : Finset (Finset (Fin 6)) :=
  {{0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 3}, {2, 4},
    {2, 5}, {3, 4, 5}}

private def col6 (e : Finset (Fin 6)) : ℕ :=
  if e = {0, 1} then 1 else if e = {0, 2} then 2 else if e = {0, 3} then 3 else
  if e = {0, 4} then 4 else if e = {0, 5} then 5 else if e = {1, 2} then 3 else
  if e = {1, 3} then 2 else if e = {1, 4} then 5 else if e = {1, 5} then 6 else
  if e = {2, 3} then 5 else if e = {2, 4} then 6 else if e = {2, 5} then 4 else 1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268872.main) := by
  intro h
  have hlin : IsLinearHypergraph E6 := by unfold IsLinearHypergraph E6; decide +kernel
  have hok : (∀ e ∈ E6, col6 e ∈ Icc 1 6) ∧
      ∀ e₁ ∈ E6, ∀ e₂ ∈ E6, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col6 e₁ ≠ col6 e₂ := by
    unfold E6 col6; decide +kernel
  have h6 : 6 ∈ {k : ℕ | 0 < k ∧ ∃ c : Finset (Fin 6) → ℕ, (∀ e ∈ E6, c e ∈ Icc 1 k) ∧
      ∀ e₁ ∈ E6, ∀ e₂ ∈ E6, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → c e₁ ≠ c e₂} := ⟨by norm_num, col6, hok⟩
  have hnum : edgeColoringNumber E6 = Fintype.card (Fin 6) := by
    rw [Fintype.card_fin]; unfold edgeColoringNumber
    refine le_antisymm (Nat.sInf_le h6) (le_csInf ⟨6, h6⟩ ?_)
    rintro k ⟨_, c, hc, hp⟩; by_contra! hlt
    have hc5 : ∀ e ∈ E6, c e ∈ Icc 1 5 := fun e he =>
      mem_Icc.2 ⟨(mem_Icc.1 (hc e he)).1, by have := (mem_Icc.1 (hc e he)).2; omega⟩
    let T : Finset (Fin 6) := {3, 4, 5}
    have ht : T ∈ E6 := by decide
    have cover (i : Fin 6) (hi : i.val < 3) : ∃ e ∈ E6, i ∈ e ∧ ¬(e ∩ T).Nonempty ∧ c e = c T := by
      let star := E6.filter (i ∈ ·)
      have hs : star.card = 5 := (by decide : ∀ j : Fin 6, j.val < 3 → (E6.filter (j ∈ ·)).card = 5) i hi
      have inj : Set.InjOn c (star : Set (Finset (Fin 6))) := fun e he f hf h => by
        obtain ⟨he, hie⟩ := mem_filter.1 he; obtain ⟨hf, hif⟩ := mem_filter.1 hf
        by_contra ne; exact hp e he f hf ne ⟨i, mem_inter.2 ⟨hie, hif⟩⟩ h
      have allC : star.image c = Icc 1 5 := eq_of_subset_of_card_le
        (fun _ hk => by obtain ⟨e, he, rfl⟩ := mem_image.1 hk; exact hc5 _ (mem_filter.1 he).1)
        (by rw [card_image_of_injOn inj, hs]; decide)
      obtain ⟨e, he, hcol⟩ := mem_image.1 (allC ▸ hc5 _ ht)
      obtain ⟨he, hie⟩ := mem_filter.1 he
      have hit : i ∉ T := (by decide : ∀ j : Fin 6, j.val < 3 → j ∉ T) i hi
      exact ⟨e, he, hie, fun h => hp _ he _ ht (fun eq => hit (eq ▸ hie)) h hcol, hcol⟩
    have tri : ∀ e ∈ E6, (0 : Fin 6) ∈ e → ¬(e ∩ T).Nonempty →
        ∃ i : Fin 6, i.val < 3 ∧ i ∉ e ∧ ∀ f ∈ E6, i ∈ f → ¬(f ∩ T).Nonempty → (f ∩ e).Nonempty := by
      decide +kernel
    obtain ⟨e, he, h0, hd, hec⟩ := cover 0 (by decide)
    obtain ⟨i, hi, hne, meet⟩ := tri e he h0 hd
    obtain ⟨f, hf, hif, hdt, hfc⟩ := cover i hi
    exact hp _ hf _ he (fun h => hne (h ▸ hif)) (meet f hf hif hdt) (hfc.trans hec.symm)
  obtain ⟨v₀, hv⟩ := h (Fin 6) E6 hlin ⟨3, by norm_num, by simp⟩ hnum
  have h13 : E6.card = 13 := by unfold E6; decide +kernel
  have hle : E6.card ≤ 6 := by
    rw [hv]
    have := card_image_le (s := univ.erase v₀) (f := fun v => ({v₀, v} : Finset (Fin 6)))
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    exact (card_union_le _ _).trans (by rw [card_singleton]; omega)
  omega
