import OMAStatements.S_oeis_a282166

open OMA.S_oeis_a282166 (pairs prediction sums threshold valid)

private def words : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, s => (List.range (s - k)).flatMap fun i => (words k (s - (i + 1))).map (List.cons (i + 1))

set_option maxRecDepth 4096 in
private lemma no_valid : ∀ w ∈ words 7 12, ¬ ((∀ p ∈ pairs w, p.1 ≠ p.2) ∧ (pairs w).Nodup) := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a282166.main) := by
  intro h
  have lls : ∀ w : List ℕ, (∀ a ∈ w, 0 < a) → w.length ≤ w.sum := fun w => by
    induction w with
    | nil => simp
    | cons a w ih => intro hp; have := hp a (by simp); have := ih fun b hb => hp b (by simp [hb]); simp; omega
  have mw : ∀ (w : List ℕ) s, w.sum ≤ s → (∀ a ∈ w, 0 < a) → w ∈ words w.length s := fun w => by
    induction w with
    | nil => simp [words]
    | cons a w ih =>
      intro s hs hp
      have ha := hp a (by simp); have hw : ∀ b ∈ w, 0 < b := fun b hb => hp b (by simp [hb])
      have := lls w hw; simp only [List.sum_cons] at hs
      simp only [List.length_cons, words, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨a - 1, by omega, w, ih _ (by omega) hw, by rw [show a - 1 + 1 = a by omega]⟩
  have hg : IsGreatest {t : ℕ | threshold t ≤ (7 : ℚ)} 2 := ⟨by norm_num [threshold], fun t ht => by
    change threshold t ≤ 7 at ht; by_contra! h
    have : (3 : ℚ) ≤ t := by exact_mod_cast (show 3 ≤ t by omega)
    have : -1 ≤ (-1 : ℚ) ^ t := by simpa [abs_pow] using neg_abs_le ((-1 : ℚ) ^ t)
    unfold threshold at ht; nlinarith [sq_nonneg ((t : ℚ) - 3)]⟩
  have pred := h 7 (by decide) 2 hg
  rw [show prediction 7 2 = 12 by norm_num [prediction]] at pred
  obtain ⟨w, hn, hv, hs⟩ := pred.1
  have hm := mw w 12 (by exact_mod_cast hs.le) hv.1
  rw [hn] at hm
  exact no_valid w hm hv.2
