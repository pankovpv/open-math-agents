import OMAStatements.S_oeis_a268495

open OMA.S_oeis_a268495

private lemma mem_e {m n : ℕ} : m ∈ earlier n ↔ ∃ k < n, a268630 k = m := by
  induction n with
  | zero => simp [earlier, greedyState]
  | succ n ih =>
    change m ∈ insert (a268630 n) (earlier n) ↔ _
    rw [Finset.mem_insert, ih]
    refine ⟨fun h => h.elim (fun h => ⟨n, Nat.lt_succ_self n, h.symm⟩) fun ⟨k, hk, he⟩ => ⟨k, Nat.lt_succ_of_lt hk, he⟩,
      fun ⟨k, hk, he⟩ => (Nat.lt_succ_iff.mp hk).eq_or_lt.elim (fun h => Or.inl (h ▸ he.symm)) fun h => Or.inr ⟨k, h, he⟩⟩

private lemma fresh (n : ℕ) : a268630 n ∉ earlier n := by
  cases n with
  | zero => simp [earlier, greedyState]
  | succ n =>
    let s := insert (a268630 n) (earlier n)
    obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (a268630 n ^ 2 + (s.sup id + 1))
    exact (Nat.sInf_mem (s := {m | m ∉ s ∧ (a268630 n ^ 2 + m).Prime})
      ⟨p - a268630 n ^ 2, fun hm => by have := Finset.le_sup (f := id) hm; dsimp at this; omega, by rwa [show a268630 n ^ 2 + (p - a268630 n ^ 2) = p by omega]⟩).1

private lemma sinj : Function.Injective a268630 := fun i j he => by
  rcases lt_trichotomy i j with h | h | h
  · exact (fresh j (mem_e.mpr ⟨i, h, he⟩)).elim
  · exact h
  · exact (fresh i (mem_e.mpr ⟨j, h, he.symm⟩)).elim

private lemma mexL (n : ℕ) : IsLeast {m : ℕ | m ∉ earlier n} (mex n) :=
  ⟨Nat.sInf_mem ⟨(earlier n).sup id + 1, fun hm => by have := Finset.le_sup (f := id) hm; dsimp at this; omega⟩, fun _ hm => Nat.sInf_le hm⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a268495.main := by
  classical
  have mloc {n k : ℕ} (hk : a268630 k = mex n) : n ≤ k := Nat.le_of_not_gt fun h => (mexL n).1 (mem_e.mpr ⟨k, h, hk⟩)
  refine ⟨fun hp n => ⟨fun hl => ?_, fun hh k hnk => ?_⟩, fun hf hp => ?_, fun hnp => ?_⟩
  · obtain ⟨k, hk⟩ := hp.2 (mex n)
    rcases (mloc hk).eq_or_lt with rfl | hlt
    · exact hk
    · have := (mexL n).2 (fresh n); have := hl k hlt; omega
  · have hle := (mexL n).2 fun hm => let ⟨j, hj, he⟩ := mem_e.mp hm; fresh k (mem_e.mpr ⟨j, hj.trans_le hnk.le, he⟩)
    rw [← hh] at hle
    exact lt_of_le_of_ne hle fun he => (Nat.ne_of_lt hnk) (hp.1 he)
  · obtain ⟨N, hN⟩ := ((Set.finite_image_iff sinj.injOn).1 hf).bddAbove
    obtain ⟨k, hk⟩ := hp.2 (mex (N + 1))
    have hnk := mloc hk
    have hhit : a268630 k = mex k := le_antisymm
      (hk ▸ (mexL (N + 1)).2 fun hm => let ⟨j, hj, he⟩ := mem_e.mp hm; (mexL k).1 (mem_e.mpr ⟨j, hj.trans_le hnk, he⟩))
      ((mexL k).2 (fresh k))
    have := hN hhit; omega
  · have hnotsurj : ¬ Function.Surjective a268630 := fun hs => hnp ⟨sinj, hs⟩
    obtain ⟨b, hb⟩ : ∃ b, ∀ k, a268630 k ≠ b := by
      simpa only [Function.Surjective, not_forall, not_exists] using hnotsurj
    refine (Set.finite_le_nat b).subset ?_
    rintro m ⟨k, hh, rfl⟩
    change a268630 k = mex k at hh; rw [hh]
    exact (mexL k).2 fun hm => let ⟨j, _, hj⟩ := mem_e.mp hm; hb j hj
