import OMAStatements.S_oeis_a388062

open Filter Finset OMA.S_oeis_a388062

private theorem extOff (s : Finset ℕ) (m : ℕ) (hz : 0 ∈ s) (hs : admissible s) :
    {b | m < b ∧ admissible (insert b s)}.Nonempty := by
  classical
  let M := max (m + 1) (s.card + 1)
  refine ⟨M.factorial, lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans (Nat.self_le_factorial _)), fun q hq => ?_⟩
  by_cases hqM : q ≤ M
  · obtain ⟨x, hx⟩ := hs q hq
    refine ⟨x, fun h hh => ?_⟩
    rcases mem_insert.mp hh with rfl | hh
    · intro hd; simpa using hx 0 hz (by simpa using (Nat.dvd_add_iff_right (Nat.dvd_factorial hq.pos hqM)).2 (Nat.add_comm x _ ▸ hd))
    · exact hx h hh
  · have : NeZero q := ⟨hq.ne_zero⟩
    obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card (show ((insert M.factorial s).image fun h : ℕ => -(h : ZMod q)).card < (univ : Finset (ZMod q)).card by
      rw [card_univ, ZMod.card]; exact (card_image_le.trans (card_insert_le _ _)).trans_lt ((le_max_right _ _).trans_lt (Nat.lt_of_not_ge hqM)))
    exact ⟨x.val, fun h hh hd => hx (mem_image.mpr ⟨h, hh, (eq_neg_of_add_eq_zero_left (by simpa using (ZMod.natCast_eq_zero_iff (x.val + h) q).mpr hd)).symm⟩)⟩

open Classical in
private noncomputable def st : ℕ → ℕ × Finset ℕ
  | 0 => (0, {0})
  | n + 1 => let (m, s) := st n; let b := sInf {b | m < b ∧ admissible (insert b s)}; (b, insert b s)

private theorem inv (n : ℕ) :
    0 ∈ (st n).2 ∧ admissible (st n).2 ∧ (st n).2 = (range (n + 1)).image (fun k => (st k).1) := by
  classical
  induction n with
  | zero => exact ⟨by simp [st], fun q hq => ⟨1, by simp [st, hq.ne_one]⟩, by simp [st]⟩
  | succ n ih =>
    have hb := isLeast_csInf (extOff _ (st n).1 ih.1 ih.2.1)
    exact ⟨mem_insert_of_mem ih.1, hb.1.2, by rw [range_add_one, image_insert, ← ih.2.2]; rfl⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a388062.main := by
  classical
  intro hl
  let a := fun k => (st k).1
  have ha : greedyOffsets a := ⟨rfl, fun n => by
    obtain ⟨hz, hs, hp⟩ := inv n
    rw [← show (st n).2 = (range (n + 1)).image a from hp]
    exact isLeast_csInf (extOff _ _ hz hs)⟩
  refine ⟨a, ha, fun n hn => ?_⟩
  let t := (range n).image a; let s := insert (a n) t
  have hnot : a n ∉ t := fun h => by
    obtain ⟨k, hk, e⟩ := mem_image.mp h
    exact (strictMono_nat_of_lt_succ (fun j => (ha.2 j).1.1) (mem_range.mp hk)).ne e
  have hs : admissible s := by obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; exact (ha.2 k).1.2
  have ht : admissible t := fun q hq => let ⟨b, hb⟩ := hs q hq; ⟨b, fun h hh => hb h (mem_insert_of_mem hh)⟩
  by_contra! h
  have hcnt (x : ℕ) : tupleCount s x = tupleCount t x := by
    unfold tupleCount; congr 1; refine filter_congr fun p _ => ⟨fun hp v hv => hp v (mem_insert_of_mem hv), fun hp v hv => ?_⟩
    rcases mem_insert.mp hv with rfl | hv
    · exact h p (by simpa [ha.1] using hp (a 0) (mem_image.mpr ⟨0, mem_range.mpr hn, rfl⟩))
        fun k hk => hp (a k) (mem_image.mpr ⟨k, mem_range.mpr hk, rfl⟩)
    · exact hp v hv
  obtain ⟨c, hc, hct⟩ := hl t ht
  obtain ⟨d, _, hds⟩ := hl s hs
  refine hc.ne' (tendsto_nhds_unique hct ((hds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr' ?_))
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with x hx
  have he : Real.log (x : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hx)).ne'
  simp only [Function.comp_apply]; rw [hcnt, card_insert_of_notMem hnot, pow_succ]; field_simp
