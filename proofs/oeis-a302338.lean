import OMAStatements.S_oeis_a302338

open OMA.S_oeis_a302338

private lemma iter2 (j : ℕ) : ∀ x, 0 < x → a^[j] (2 * x) = 2 * a^[j] x := by
  induction j with
  | zero => intro _ _; rfl
  | succ j ih =>
    intro x hx
    have h2 : a (2 * x) = 2 * a x := by
      unfold a
      rw [show padicValNat 2 (2 * x) = padicValNat 2 x + 1 by rw [padicValNat.mul (by norm_num) hx.ne', padicValNat_self]; ring, pow_succ]
      ring
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h2, ih _ (by unfold a; positivity)]

private lemma key (t : ℕ) : ∀ n, 0 < n → collatz^[t] n = 1 → (∀ s < t, collatz^[s] n ≠ 1) →
    IsLeast {j : ℕ | ∃ e : ℕ, a^[j] n = 2 ^ e} (tripCount n t) := by
  induction t with
  | zero =>
    intro n _ h1 _
    simp only [Function.iterate_zero, id] at h1; subst h1
    rw [show tripCount 1 0 = 0 by simp [tripCount]]
    exact ⟨⟨0, by simp⟩, fun j _ => Nat.zero_le j⟩
  | succ t ih =>
    intro n hn h1 hf
    have hn1 : n ≠ 1 := by simpa using hf 0 (Nat.succ_pos t)
    have h1' : collatz^[t] (collatz n) = 1 := by rwa [← Function.iterate_succ_apply]
    have hf' : ∀ s < t, collatz^[s] (collatz n) ≠ 1 := fun s hs => by rw [← Function.iterate_succ_apply]; exact hf (s + 1) (by omega)
    rw [show tripCount n (t + 1) = (if n % 2 = 1 then 1 else 0) + tripCount (collatz n) t by
      unfold tripCount; rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ', add_comm]; congr 1]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm : 0 < m := by omega
      have hc : collatz (2 * m) = m := by unfold collatz; rw [if_pos (by omega)]; omega
      rw [hc] at h1' hf' ⊢
      rw [if_neg (by omega), zero_add]
      have hset : {j : ℕ | ∃ e : ℕ, a^[j] (2 * m) = 2 ^ e} = {j : ℕ | ∃ e : ℕ, a^[j] m = 2 ^ e} := by
        ext j; simp only [Set.mem_setOf_eq, iter2 j m hm]
        refine ⟨fun ⟨e, he⟩ => ?_, fun ⟨e, he⟩ => ⟨e + 1, by rw [pow_succ, he]; ring⟩⟩
        cases e with | zero => omega | succ e => exact ⟨e, by rw [pow_succ] at he; omega⟩
      rw [hset]; exact ih m hm h1' hf'
    · have hc : collatz (2 * m + 1) = 3 * (2 * m + 1) + 1 := by unfold collatz; rw [if_neg (by omega)]
      rw [hc] at h1' hf' ⊢
      obtain ⟨hmem, hlow⟩ := ih _ (by omega) h1' hf'
      rw [if_pos (by omega), Nat.add_comm 1]
      have hstep (j : ℕ) : a^[j + 1] (2 * m + 1) = a^[j] (3 * (2 * m + 1) + 1) := by
        rw [Function.iterate_succ_apply]; unfold a; rw [padicValNat.eq_zero_of_not_dvd (by omega)]; simp
      refine ⟨by show ∃ e, a^[_ + 1] (2 * m + 1) = 2 ^ e; rw [hstep]; exact hmem, fun j hj => ?_⟩
      cases j with
      | zero =>
        obtain ⟨e, he⟩ := hj; simp only [Function.iterate_zero, id] at he
        cases e with | zero => simp at he; omega | succ e => rw [pow_succ] at he; omega
      | succ j =>
        have := hlow (show ∃ e, a^[j] (3 * (2 * m + 1) + 1) = 2 ^ e by rw [← hstep]; exact hj)
        omega

theorem OMA.solution : type_of% @OMA.S_oeis_a302338.main := fun hC n hn =>
  let h := hC n hn
  ⟨tripCount n (Nat.find h), by unfold A006667; rw [dif_pos h],
    key _ n hn (Nat.find_spec h) fun _ hs => Nat.find_min h hs⟩
