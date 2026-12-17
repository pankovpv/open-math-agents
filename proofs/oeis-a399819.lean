import OMAStatements.S_oeis_a399819

open OMA.S_oeis_a399819 Finset

private def offsets : List ℕ :=
  [0, 2, 6, 12, 18, 20, 26, 32, 36, 42, 48, 56, 60, 68, 72, 78,
    86, 90, 98, 102, 110, 116, 120, 126, 128, 132, 138, 146, 152, 156, 158]

set_option maxRecDepth 4096 in
private theorem smallAdm :
    ∀ p : Fin 32, p.1.Prime → ∃ r : Fin 32, r.1 < p.1 ∧ ∀ a ∈ offsets.toFinset, a % p.1 ≠ r.1 := by decide

private theorem offCard : offsets.toFinset.card = 31 := by decide

private theorem consecOff : ∀ i : Fin 30, offsets[i.1]'(by change i.1 < 31; omega) ≤ offsets[i.1 + 1]'(by change i.1 + 1 < 31; omega) ∧
    offsets[i.1 + 1]'(by change i.1 + 1 < 31; omega) ≤ offsets[i.1]'(by change i.1 < 31; omega) + 8 := by decide

theorem OMA.solution : type_of% @OMA.S_oeis_a399819.main := fun hl => by
  have adm : admissible offsets.toFinset := fun p hp => by
    by_cases hs : p < 32
    · obtain ⟨r, hr, h⟩ := smallAdm ⟨p, hs⟩ hp; exact ⟨r.1, hr, h⟩
    · classical
      let res := offsets.toFinset.image (· % p)
      have hc : res.card ≤ 31 := card_image_le.trans offCard.le
      have hsub : ¬ range p ⊆ res := fun h => by have := card_le_card h; rw [card_range] at this; omega
      obtain ⟨r, hr, hnot⟩ := not_subset.mp hsub
      exact ⟨r, mem_range.mp hr, fun a ha he => hnot (mem_image.mpr ⟨a, ha, he⟩)⟩
  obtain ⟨p, hp, ht⟩ := hl _ adm 127
  have conn : ∀ i : ℕ, (hi : i < offsets.length) → Relation.ReflTransGen near p (p + offsets[i]) := fun i => by
    induction i with
    | zero => intro _; simpa [offsets] using Relation.ReflTransGen.refl
    | succ i ih =>
      intro hi
      have hpair := consecOff ⟨i, by change i + 1 < 31 at hi; omega⟩
      change offsets[i] ≤ offsets[i + 1] ∧ offsets[i + 1] ≤ offsets[i] + 8 at hpair
      exact (ih (by omega)).tail ⟨ht offsets[i + 1] (List.mem_toFinset.mpr (List.getElem_mem _)), by omega, by omega⟩
  have hfin : (cluster p).Finite := by
    let F := (p + 12).factorial
    have large : p + 12 ≤ F := Nat.self_le_factorial _
    have bound {q} (h : Relation.ReflTransGen near p q) : q ≤ F + 1 := by
      induction h with
      | refl => omega
      | @tail _ m _ step ih =>
        by_contra! hlarge
        have hlo : F + 2 ≤ m := by omega
        have hhi : m ≤ F + 9 := by unfold near at step; omega
        have hdf : m - F ∣ F := Nat.dvd_factorial (by omega) (by omega)
        have hd := dvd_add hdf (dvd_refl (m - F))
        rw [show F + (m - F) = m by omega] at hd
        rcases (Nat.dvd_prime step.1).mp hd with h | h <;> omega
    exact (Set.finite_Iic (F + 1)).subset fun _ h => bound h.2
  have hlo {q} (h : Relation.ReflTransGen near p q) : 127 ≤ q := by
    induction h with
    | refl => exact hp
    | @tail _ y _ step ih =>
      by_contra! hn
      exact (by decide : ∀ p : Fin 127, 119 ≤ p.1 → ¬ p.1.Prime) ⟨y, hn⟩ (by change 119 ≤ y; unfold near at step; omega) step.1
  refine ⟨p, by simpa using ht 0 (by decide), hfin, fun _ h => hlo h.2, ?_⟩
  have hsub : (↑(offsets.toFinset.image (p + ·)) : Set ℕ) ⊆ cluster p := fun q hq => by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ha)
    exact ⟨ht _ ha, conn i hi⟩
  have hle := Set.encard_mono hsub
  rwa [Set.encard_coe_eq_coe_finsetCard, card_image_of_injective _ fun _ _ h => Nat.add_left_cancel h, offCard] at hle
