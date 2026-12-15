import OMAStatements.S_oeis_a072493

-- Credit: @ivillar.

open OMA.S_oeis_a072493

private def M : ℕ → ℕ
  | 0 => 1
  | L + 1 => 4 * ((M L + 2) / 3)

private lemma M_pos : ∀ L, 1 ≤ M L
  | 0 => le_rfl
  | L + 1 => by have := M_pos L; show 1 ≤ 4 * ((M L + 2) / 3); omega

private lemma le_iff : ∀ L m, (digits43 m).length ≤ L ↔ m < M L
  | 0, m => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [digits43, M]
    · rw [digits43, if_neg (by omega), List.length_cons]; show _ ↔ m < 1; omega
  | L + 1, m => by
    have := M_pos L
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [digits43]; simp only [ite_true, List.length_nil]; show 0 ≤ L + 1 ↔ 0 < 4 * ((M L + 2) / 3); omega
    · rw [digits43, if_neg (by omega), List.length_cons, Nat.add_le_add_iff_right, le_iff L]
      show 3 * (m / 4) < M L ↔ m < 4 * ((M L + 2) / 3); omega

private lemma psum : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 2), a k = (M n + 2) / 3
  | 0 => by simp [Finset.sum_range_succ, a, M]
  | n + 1 => by
    have ha : a (n + 2) = ((∑ k ∈ Finset.range (n + 2), a k) + 2) / 3 := by
      rw [a, Fin.sum_univ_eq_sum_range a]
    rw [Finset.sum_range_succ, ha, psum n]
    show (M n + 2) / 3 + ((M n + 2) / 3 + 2) / 3 = (4 * ((M n + 2) / 3) + 2) / 3; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a072493.main := by
  have mono L : M L ≤ M (L + 1) := by have := M_pos L; show M L ≤ 4 * ((M L + 2) / 3); omega
  have as2 n : a (n + 2) = (M (n + 1) + 2) / 3 - (M n + 2) / 3 := by
    have h1 := psum (n + 1); rw [Finset.sum_range_succ, psum n] at h1; omega
  have cm3 a b (hab : a ≤ b) : ((Finset.Ico a b).filter (3 ∣ ·)).card = (b + 2) / 3 - (a + 2) / 3 := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      rw [Nat.Ico_succ_right_eq_insert_Ico hab, Finset.filter_insert]
      split_ifs <;> [rw [Finset.card_insert_of_notMem (by simp), ih]; rw [ih]] <;> omega
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨L, rfl⟩ : ∃ L, n = L + 1 := ⟨n - 1, by omega⟩
    rw [show L + 1 - 1 = L by omega]
    rcases L with _ | j
    · rw [show {m : ℕ | 3 ∣ m ∧ (digits43 m).length = 0} = ↑((Finset.Ico 0 (M 0)).filter (3 ∣ ·)) by
        ext m; simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_Ico]; have := le_iff 0 m; omega,
        Set.ncard_coe_finset, cm3 0 (M 0) (Nat.zero_le _)]
      rw [show a 1 = 1 by rw [a]]; rfl
    · rw [show {m : ℕ | 3 ∣ m ∧ (digits43 m).length = j + 1} = ↑((Finset.Ico (M j) (M (j + 1))).filter (3 ∣ ·)) by
        ext m; simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_Ico]
        have h1 := le_iff j m; have h2 := le_iff (j + 1) m; omega,
        Set.ncard_coe_finset, cm3 _ _ (mono j), as2 j]
  · obtain ⟨L, rfl⟩ : ∃ L, n = L + 1 := ⟨n - 1, by omega⟩
    rcases L with _ | j
    · rw [show {m : ℕ | (if m = 0 then 1 else (digits43 m).length) = 0 + 1} = ↑(Finset.range (M 1)) by
        ext m; simp only [Set.mem_setOf_eq, Finset.coe_range, Set.mem_Iio]
        have h1 := le_iff 0 m; have h2 := le_iff 1 m; have h3 : M 1 = 4 := rfl; have h4 : M 0 = 1 := rfl
        split_ifs <;> omega,
        Set.ncard_coe_finset, Finset.card_range, show a 1 = 1 by rw [a]]; rfl
    · have hm0 := M_pos j; have hm1 := M_pos (j + 1); have hm2 := mono j
      rw [show {m : ℕ | (if m = 0 then 1 else (digits43 m).length) = j + 1 + 1} = ↑(Finset.Ico (M (j + 1)) (M (j + 2))) by
        ext m; simp only [Set.mem_setOf_eq, Finset.coe_Ico, Set.mem_Ico]
        have h1 := le_iff (j + 1) m; have h2 := le_iff (j + 2) m; split_ifs <;> omega,
        Set.ncard_coe_finset, Nat.card_Ico, as2 j]
      have e1 : M (j + 2) = 4 * ((M (j + 1) + 2) / 3) := rfl
      have e2 : M (j + 1) = 4 * ((M j + 2) / 3) := rfl
      omega
