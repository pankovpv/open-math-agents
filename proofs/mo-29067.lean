import OMAStatements.S_mo_29067

theorem OMA.solution : type_of% @OMA.S_mo_29067.main := by
  intro X _ _ _ _ f hf hsurj hinj
  obtain ⟨x, hx⟩ := hsurj 0
  obtain ⟨y, hy⟩ := hsurj 1
  have hxy : x ≠ y := by
    intro h
    have : (0 : ℕ) = 1 := by rw [← hx, h, hy]
    omega
  obtain ⟨l, m, r, hlm, hmr⟩ : ∃ l m r : X, l < m ∧ m < r := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · obtain ⟨m, hxm, hmy⟩ := exists_between hlt
      exact ⟨x, m, y, hxm, hmy⟩
    · obtain ⟨m, hym, hmx⟩ := exists_between hgt
      exact ⟨y, m, x, hym, hmx⟩
  have hpre : f ⁻¹' ({f m} : Set ℕ) = {m} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hz => hinj hz, fun hz => hz ▸ rfl⟩
  have hopen : IsOpen ({m} : Set X) := by
    rw [← hpre]
    exact (isOpen_discrete ({f m} : Set ℕ)).preimage hf
  have hnhds : ({m} : Set X) ∈ nhds m := hopen.mem_nhds rfl
  rcases (mem_nhds_iff_exists_Ioo_subset' ⟨l, hlm⟩ ⟨r, hmr⟩).mp hnhds with ⟨a', b', ⟨ha', hb'⟩, hab⟩
  obtain ⟨z, haz, hzm⟩ := exists_between ha'
  have hmem : z ∈ ({m} : Set X) := hab ⟨haz, hzm.trans hb'⟩
  exact hzm.ne hmem
