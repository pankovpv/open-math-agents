import OMAStatements.S_oeis_a055170
open List OMA.S_oeis_a055170

private lemma nd (l : List ℕ) : l.eraseDups.Nodup := by
  cases l with
  | nil => simp
  | cons x xs => rw [eraseDups_cons, nodup_cons]; exact ⟨by simp [mem_eraseDups], nd _⟩
termination_by l.length
decreasing_by simpa using Nat.lt_succ_of_le (length_filter_le _ _)

private lemma zc (n : ℕ) : (stage n).count 0 = n + 1 := by
  induction n with
  | zero => simp [stage]
  | succ n ih =>
    have h0 : 0 ∈ stage n := count_pos_iff.mp (by omega)
    have hseg : (nextSegment (stage n)).count 0 = 1 := by
      rw [nextSegment, count_flatMap]
      have hc := count_flatMap (l := (stage n).eraseDups) (f := fun x => [x]) (x := 0)
      rw [flatMap_singleton'] at hc
      rw [← count_eq_one_of_mem (nd (stage n)) (mem_eraseDups.mpr h0), hc]
      exact congrArg sum (map_congr_left fun x hx => by
        simp [Function.comp_apply, count_cons, (count_pos_iff.mpr (mem_eraseDups.mp hx)).ne'])
    simp [stage, ih, hseg, Nat.add_assoc]

private lemma sc (n : ℕ) : ∀ k ≤ n, k ∈ stage n := by
  induction n with
  | zero => intro k hk; simp [stage, Nat.eq_zero_of_le_zero hk]
  | succ n ih =>
    intro k hk; rw [stage]
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact mem_append_right _ (mem_flatMap.mpr ⟨0, mem_eraseDups.mpr (ih 0 (Nat.zero_le _)), by simp [zc]⟩)
    · exact mem_append_left _ (ih k (Nat.le_of_lt_succ hlt))

private lemma sl (n : ℕ) : n < (stage n).eraseDups.length := by
  simpa using nodup_range.length_le_of_subset fun k hk => mem_eraseDups.mpr (sc n k (Nat.le_of_lt_succ (mem_range.mp hk)))

private lemma fop {n m : ℕ} (h : n ≤ m) : (stage n).eraseDups <+: (stage m).eraseDups := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | step _ ih => rw [stage, eraseDups_append]; exact ih.trans (prefix_append _ _)

private lemma st {j m : ℕ} (h : j ≤ m) :
    a j = (stage m).eraseDups[j]'((sl j).trans_le (fop h).length_le) := by
  rw [a, getD_eq_getElem _ _ (sl j)]; exact (fop h).getElem (sl j)

theorem OMA.solution : type_of% @OMA.S_oeis_a055170.main :=
  ⟨fun i j h => (nd (stage (max i j))).getElem_inj_iff.mp
    ((st (le_max_left i j)).symm.trans (h.trans (st (le_max_right i j)))),
   fun x => let ⟨j, hj, he⟩ := mem_iff_getElem.mp (mem_eraseDups.mpr (sc x x le_rfl))
    ⟨j, (st (le_max_left j x)).trans (((fop (le_max_right j x)).getElem hj).symm.trans he)⟩⟩
