import OMAStatements.S_oeis_a197702

/-! John W. Layman’s signed odd sums, OEIS A197702.
Statement #21874 and first proof #22425. The square-sum identity and minimum
argument follow #22425. The construction below inducts on the half-deficit:
adjoining the next odd number with a minus sign adds precisely that number.
-/

open OMA.S_oeis_a197702 in
theorem OMA.solution : type_of% @OMA.S_oeis_a197702.main := by
  have hSO (k : ℕ) : SO k = k ^ 2 := by
    induction k with
    | zero => simp [SO]
    | succ k ih => simp only [SO] at ih ⊢; rw [Finset.sum_range_succ, ih]; ring
  have hext {x : ℤ} {j : ℕ} (h : Rep x j) (s : ℤ) (hs : s = 1 ∨ s = -1) :
      Rep (x + s * (2 * j + 1)) (j + 1) := by
    obtain ⟨e, he, rfl⟩ := h
    refine ⟨Function.update e j s, fun i => by by_cases hi : i = j <;> simp [hi, Function.update, hs, he], ?_⟩
    rw [Finset.sum_range_succ, Function.update_self]
    congr 1; exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_range.mp hi).ne]
  have hcov : ∀ j d : ℕ, d ≤ 2 * j → d ≠ 2 → Rep ((j : ℤ) ^ 2 - 2 * d) j := by
    intro j; induction j with
    | zero =>
      intro d hd _
      obtain rfl : d = 0 := by omega
      exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp⟩
    | succ j ih =>
      intro d hd hne
      by_cases low : d ≤ 2 * j
      · convert hext (ih d low hne) 1 (Or.inl rfl) using 1; push_cast; ring
      · have hz : (d : ℤ) = ((d - (2 * j + 1) : ℕ) : ℤ) + (2 * (j : ℤ) + 1) := by omega
        convert hext (ih (d - (2 * j + 1)) (by omega) (by omega)) (-1) (Or.inr rfl) using 1
        push_cast; rw [hz]; ring
  have hsuf {n j d : ℕ} (h : n + 2 * d = j ^ 2) (hd : d ≤ 2 * j) (hn : d ≠ 2) : Rep n j := by
    have hz : (n : ℤ) + 2 * d = (j : ℤ) ^ 2 := by exact_mod_cast h
    simpa only [← hz, add_sub_cancel_right] using hcov j d hd hn
  have hnec {n j : ℕ} (h : Rep n j) : ∃ d : ℕ, d ≠ 2 ∧ n + 2 * d = j ^ 2 := by
    obtain ⟨e, he, eq⟩ := h
    suffices ∀ m, ∃ d : ℕ, d ≠ 2 ∧ (∑ i ∈ Finset.range m, e i * (2 * (i : ℤ) + 1)) + 2 * d = (m : ℤ) ^ 2 by
      obtain ⟨d, hd, h⟩ := this j; rw [← eq] at h; exact ⟨d, hd, by exact_mod_cast h⟩
    intro m; induction m with
    | zero => exact ⟨0, by decide, by simp⟩
    | succ m ih =>
      obtain ⟨d, hd, h⟩ := ih; rw [Finset.sum_range_succ]
      rcases he m with hp | hm
      · exact ⟨d, hd, by rw [hp]; push_cast; linarith only [h]⟩
      · exact ⟨d + (2 * m + 1), by cases m with | zero => simp at h; omega | succ m => omega,
          by rw [hm]; push_cast; linarith only [h]⟩
  have ha (n K : ℕ) (hK : 0 < K) (hr : Rep (n : ℤ) K) (hm : ∀ j, 0 < j → j < K → ¬ Rep (n : ℤ) j) : a n = K :=
    le_antisymm (Nat.sInf_le ⟨hK, hr⟩) (le_csInf ⟨K, hK, hr⟩ fun j ⟨hj, h⟩ => by
      by_contra hlt; exact hm j hj (by omega) h)
  simp only [hSO]
  refine ⟨fun k hk => ha _ _ hk (hsuf (d := 0) (by simp) (by omega) (by decide)) fun j _ hj hr => by
    obtain ⟨d, _, eq⟩ := hnec hr; have := Nat.pow_lt_pow_left hj (by decide : 2 ≠ 0); omega, fun n k lo hi => ?_⟩
  rcases k with _ | p
  · simp at hi
  simp only [Nat.succ_sub_one] at lo
  let t := (p + 1) ^ 2 - n
  have htot : n + t = (p + 1) ^ 2 := by dsimp [t]; omega
  have sq1 : (p + 1) ^ 2 = p ^ 2 + 2 * p + 1 := by ring
  have sq2 : (p + 2) ^ 2 = (p + 1) ^ 2 + 2 * p + 3 := by ring
  have sq3 : (p + 3) ^ 2 = (p + 1) ^ 2 + 4 * p + 8 := by ring
  have hmin (J : ℕ) (hJ : 0 < J) (w : Rep n J)
      (gap : ∀ j d : ℕ, p < j → j < J → d ≠ 2 → n + 2 * d ≠ j ^ 2) : a n = J :=
    ha n J hJ w fun j _ hj hr => by
      obtain ⟨d, hd, eq⟩ := hnec hr
      by_cases sm : j ≤ p
      · have := Nat.pow_le_pow_left sm 2; omega
      · exact gap j d (by omega) hj hd eq
  change (t = 4 → a n = p + 3) ∧ (t ≠ 4 → Odd t → a n = p + 2) ∧ (t ≠ 4 → ¬ Odd t → a n = p + 1)
  refine ⟨fun h => hmin _ (by omega) (hsuf (d := 2 * p + 6) (by omega) (by omega) (by omega)) fun j d hj hj' hd => by
      obtain rfl | rfl : j = p + 1 ∨ j = p + 2 := by omega
      all_goals omega,
    fun _ ht => by
      obtain ⟨v, hv⟩ := ht
      exact hmin _ (by omega) (hsuf (d := v + p + 2) (by omega) (by omega) (by omega)) fun j d hj hj' _ => by
        obtain rfl : j = p + 1 := by omega
        omega,
    fun h ht => by
      rw [Nat.odd_iff] at ht
      exact hmin _ (by omega) (hsuf (d := t / 2) (by omega) (by omega) (by omega)) fun _ _ _ _ _ => by omega⟩
