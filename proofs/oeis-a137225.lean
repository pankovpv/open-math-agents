import OMAStatements.S_oeis_a137225
open OMA.S_oeis_a137225

private def L : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 3 * L n + 2

private lemma adj (n : ℕ) : L n < L (n + 1) ∧ L (n + 1) ≤ 3 * L n + 1 := by
  induction n with
  | zero => decide
  | succ n ih => change L (n + 1) < 3 * L n + 2 ∧ 3 * L n + 2 ≤ 3 * L (n + 1) + 1; omega

private lemma dsum : ∀ n, (Nat.digits 3 (L n)).sum = n
  | 0 => rfl
  | 1 => by decide
  | n + 2 => by
    rw [L, Nat.digits_def' (by decide) (by omega), List.sum_cons,
      show (3 * L n + 2) % 3 = 2 by omega, show (3 * L n + 2) / 3 = L n by omega, dsum n, Nat.add_comm]

private lemma lst (x : ℕ) : L (Nat.digits 3 x).sum ≤ x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rcases x.eq_zero_or_pos with rfl | hx
    · exact le_rfl
    · have hq := ih (x / 3) (by omega)
      rw [Nat.digits_def' (by decide) hx, List.sum_cons, Nat.add_comm]
      generalize (Nat.digits 3 (x / 3)).sum = n at hq ⊢
      have h1 := (adj n).2
      have h2 : L (n + 2) = 3 * L n + 2 := rfl
      have he := Nat.div_add_mod x 3
      rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with h | h | h <;>
        simp only [h, Nat.add_zero] <;> omega

private lemma fm (m : ℕ) : L (2 * m) = 3 ^ m - 1 ∧ L (2 * m + 1) = 2 * 3 ^ m - 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have : 0 < 3 ^ m := by positivity
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, show 2 * m + 2 + 1 = 2 * m + 1 + 2 by omega]
    simp only [L, pow_succ, ih.1, ih.2]; omega

private lemma mem (n : ℕ) : InA062318 (L n) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact ⟨m, Or.inl (fm m).1⟩
  · exact ⟨m, Or.inr (fm m).2⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a137225.main := fun k _ => by
  have hT : T k 3 = L k := by
    unfold T; refine le_antisymm (Nat.sInf_le (dsum k)) ?_
    have h : (Nat.digits 3 (sInf {x : ℕ | (Nat.digits 3 x).sum = k})).sum = k :=
      Nat.sInf_mem (s := {x : ℕ | (Nat.digits 3 x).sum = k}) ⟨L k, dsum k⟩
    simpa only [h] using lst (sInf {x : ℕ | (Nat.digits 3 x).sum = k})
  have hm : StrictMono L := strictMono_nat_of_lt_succ fun n => (adj n).1
  have hi := Set.infinite_of_injective_forall_mem (s := Set.ofPred InA062318) hm.injective mem
  have hr : ∀ x, InA062318 x → x ∈ Set.range L := by
    rintro x ⟨m, rfl | rfl⟩
    · exact ⟨2 * m, (fm m).1⟩
    · exact ⟨2 * m + 1, (fm m).2⟩
  have ht : (fun n => InA062318 (L n)) = fun _ => True :=
    funext fun n => propext ⟨fun _ => trivial, fun _ => mem n⟩
  rw [hT, A062318, Nat.add_sub_cancel]
  simpa only [ht, Nat.nth_true] using Nat.nth_comp_of_strictMono (n := k) hm hr fun h => (hi h).elim
