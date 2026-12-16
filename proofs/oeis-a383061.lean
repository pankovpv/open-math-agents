import OMAStatements.S_oeis_a383061

open OMA.S_oeis_a383061

theorem OMA.solution : type_of% @OMA.S_oeis_a383061.main := by
  let Bridge (b : ℕ) := admissible b ∧ (∀ m, follows m b) ∧ ∀ m, admissible m → follows b m
  have bridges (t : ℕ) : ∃ b, t < b ∧ Bridge b := by
    let ds := List.replicate (t + 1) 0 ++ [2]
    let b := Nat.ofDigits 10 ds
    have grows (k : ℕ) : k + 1 ≤ Nat.ofDigits 10 (List.replicate k 0 ++ [2]) := by
      induction k with | zero => decide | succ k ih => rw [List.replicate_succ, List.cons_append, Nat.ofDigits_cons]; omega
    have hb : t < b := by have := grows (t + 1); change t < Nat.ofDigits 10 (List.replicate (t + 1) 0 ++ [2]); omega
    have hd : Nat.digits 10 b = ds := Nat.digits_ofDigits 10 (by decide) _ (fun x hx => by simp [ds] at hx; omega) (fun _ => by simp [ds])
    have rev : ds.reverse = 2 :: List.replicate (t + 1) 0 := by simp [ds]
    refine ⟨b, hb, ?_, fun m => by simp [follows, firstDigit, hd, rev, digitStep], fun m _ => by
      simp [follows, lastDigit, hd, ds, List.replicate_succ, digitStep]; omega⟩
    rw [admissible, hd, rev, List.replicate_succ, List.isChain_cons_cons]
    exact ⟨by simp [digitStep], by simpa only [← List.replicate_succ] using List.isChain_replicate_of_rel (t + 1) (by simp [digitStep] : digitStep 0 0)⟩
  have st (n : ℕ) : state (n + 1) = (insert (a n) (state n).1, a n) := rfl
  have used (n : ℕ) : (state n).1 = (Finset.range n).image a := by
    induction n with | zero => simp [state] | succ n ih => simp [st, Finset.range_add_one, ih]
  have chosen (n : ℕ) : admissible (a n) ∧ a n ∉ (state n).1 ∧ follows (state n).2 (a n) := by
    obtain ⟨b, hb, hadm, hin, _⟩ := bridges ((state n).1.sup id)
    exact Nat.sInf_mem (s := {m | admissible m ∧ m ∉ (state n).1 ∧ follows (state n).2 m})
      ⟨b, hadm, fun H => (not_lt_of_ge (Finset.le_sup (f := id) H)) hb, hin _⟩
  have inj : Function.Injective a := fun i j eq => by
    have dist {x y : ℕ} (hxy : x < y) (e : a x = a y) : False :=
      (chosen y).2.1 (by rw [used]; exact Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr hxy, e⟩)
    rcases lt_trichotomy i j with h | h | h
    · exact (dist h eq).elim
    · exact h
    · exact (dist h eq.symm).elim
  have unused (m : ℕ) (hm : ¬ ∃ n, a n = m) (n : ℕ) : m ∉ (state n).1 := fun h => by
    rw [used] at h; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h; exact hm ⟨i, hi⟩
  have covers {m : ℕ} (hm : admissible m) : ∃ n, a n = m := by
    by_contra h
    obtain ⟨N, hN⟩ := ((Set.finite_Iic m).preimage inj.injOn).bddAbove
    obtain ⟨b, hb, hbr⟩ := bridges ((state (N + 1)).1.sup id)
    have hbo : ∃ n, a n = b := by
      by_contra hnb
      exact (Set.infinite_range_of_injective inj) ((Set.finite_le_nat b).subset
        (Set.range_subset_iff.mpr fun n => Nat.sInf_le ⟨hbr.1, unused b hnb n, hbr.2.1 _⟩))
    obtain ⟨j, hj⟩ := hbo
    have hlarge : N < j := by
      by_contra! hjN
      exact (not_lt_of_ge (Finset.le_sup (f := id) (by rw [used]; exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), hj⟩))) hb
    have small : a (j + 1) ≤ m := Nat.sInf_le ⟨hm, unused m h _, by rw [st]; simpa only [hj] using hbr.2.2 m hm⟩
    have := hN (show j + 1 ∈ a ⁻¹' Set.Iic m from small); omega
  intro m
  rw [show (∃ n, a n = m) ↔ admissible m from ⟨fun ⟨n, h⟩ => h ▸ (chosen n).1, covers⟩]
  simp only [admissible, inEntry]
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
  simp only [hm, true_and, List.isChain_iff_forall_rel_of_append_cons_cons, digitStep]
  exact ⟨fun h => by by_contra h'; push Not at h'; exact h fun c d s t eq hd => h' c d ⟨s, t, by simp [eq]⟩ hd,
    fun ⟨c, d, ⟨s, t, hst⟩, hd, hdc⟩ hc => by have := hc (a := c) (b := d) (l₁ := s) (l₂ := t) (by rw [← hst]; simp) hd; omega⟩
