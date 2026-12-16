import OMAStatements.S_oeis_a166245

open OMA.S_oeis_a166245 Function

theorem OMA.solution : type_of% @OMA.S_oeis_a166245.main := by
  have omax {x b : ℕ} (hb : ∀ j, step^[j] x ≤ b) : ∃ i, ∀ j, step^[j] x ≤ step^[i] x := by
    obtain ⟨_, ⟨i, rfl⟩, hm⟩ := Set.exists_max_image (Set.range fun j => step^[j] x) id
      ((Set.finite_Iic b).subset fun _ ⟨j, hj⟩ => hj ▸ hb j) (Set.range_nonempty _)
    exact ⟨i, fun j => hm _ ⟨j, rfl⟩⟩
  have mm {x i : ℕ} (hx : 0 < x) (hm : ∀ j, step^[j] x ≤ step^[i] x) : step^[i] x ∈ members :=
    ⟨hx.trans_le (hm 0), fun k => by simpa only [iterate_add_apply] using hm (k + i)⟩
  have hcyc : noNontrivialCycles ↔ strictAtMembers :=
    ⟨fun hc x hx => ⟨fun hm k hk => lt_of_le_of_ne (hm.2 k) (hc x hx k hk),
        fun hs => ⟨by omega, fun k => by cases k with | zero => exact le_rfl | succ k => exact (hs _ (Nat.succ_pos k)).le⟩⟩,
     fun hs x hx p hp hret => by
      have hper : IsPeriodicPt step p x := hret
      obtain ⟨i, hm⟩ := omax (b := (Finset.range p).sup fun i => step^[i] x) fun j => by
        rw [← hper.iterate_mod_apply j]
        exact Finset.le_sup (f := fun i => step^[i] x) (Finset.mem_range.mpr (Nat.mod_lt _ hp))
      exact ((hs _ (hx.trans_le (hm 0))).mp (mm (by omega) hm) p hp).ne
        (by rw [← iterate_add_apply, Nat.add_comm p i, iterate_add_apply, hret])⟩
  have hbnd (x : ℕ) (hx : 0 < x) : (∃ b, ∀ j, step^[j] x ≤ b) ↔ reachesMember x :=
    ⟨fun ⟨_, hb⟩ => let ⟨i, hm⟩ := omax hb; ⟨i, mm hx hm⟩,
     fun ⟨i, hi⟩ => ⟨max ((Finset.range i).sup fun k => step^[k] x) (step^[i] x), fun j => by
      by_cases hj : j < i
      · exact (Finset.le_sup (f := fun k => step^[k] x) (Finset.mem_range.mpr hj)).trans (le_max_left _ _)
      · have hle := hi.2 (j - i); rw [← iterate_add_apply, show j - i + i = j by omega] at hle; exact hle.trans (le_max_right _ _)⟩⟩
  have hone : IsFixedPt step 1 := by decide
  refine ⟨hcyc, hbnd, ⟨fun hc => ⟨hcyc.mp fun x hx p hp hret => by
      obtain ⟨i, hi⟩ := hc x (by omega)
      have hper : IsPeriodicPt step p x := hret
      have hr := (hper.const_mul i).eq
      have hge : i ≤ i * p := by simpa using Nat.mul_le_mul_left i hp
      rw [show i * p = (i * p - i) + i by omega, iterate_add_apply, hi, (hone.iterate _).eq] at hr; omega,
    fun x hx => let ⟨i, hi⟩ := hc x hx; ⟨i, hi ▸ ⟨by decide, fun k => (hone.iterate k).eq.le⟩⟩⟩,
    fun ⟨hs, reaches⟩ => by
      have fm : ∀ x ∈ members, ∃ t, step^[t] x = 1 := fun x => by
        induction x using Nat.strong_induction_on with
        | h x ih =>
          intro hm
          by_cases hx : x = 1; · exact ⟨0, hx⟩
          by_cases hx2 : x = 2; · subst x; exact ⟨1, by decide⟩
          have spos : 0 < step x := by have := hm.1; unfold step; split <;> first | decide | (split <;> omega)
          obtain ⟨j, hj⟩ := reaches (step x) spos
          obtain ⟨t, ht⟩ := ih _ ((hs x (by have := hm.1; omega)).mp hm (j + 1) (by omega)) hj
          exact ⟨t + (j + 1), by simpa only [iterate_add_apply, iterate_succ_apply] using ht⟩
      exact fun x hx => let ⟨j, hj⟩ := reaches x hx; let ⟨t, ht⟩ := fm _ hj; ⟨t + j, by simpa only [iterate_add_apply] using ht⟩⟩⟩
