import OMAStatements.S_oeis_a357081

open OMA.S_oeis_a357081

private def spr (p : ℕ) (s : ℕ → ℕ) (i : ℕ) : ℕ := if i < p then s i + 1 else if i = p then 3 else s (i - 1) + 1
private def sl (n : ℕ) := (4 - n % 4) % 4
private def cm (n : ℕ) := n - (n + 3) / 4

theorem OMA.solution : type_of% @OMA.S_oeis_a357081.main := by
  have sn (n : ℕ) : state (n + 1) = step (state n) := Function.iterate_succ_apply' _ _ _
  have lo : ∀ n i, 3 ≤ state n i := fun n => by
    induction n with
    | zero => intro i; change 3 ≤ i + 3; omega
    | succ n ih => intro i; rw [sn]; unfold step; split_ifs <;> apply ih
  have ss : ∀ n, state n = spr (sl n) (state (cm n)) := fun n => by
    induction n with
    | zero => funext i; cases i <;> rfl
    | succ n ih =>
      rw [sn n, ih]
      by_cases hn : n % 4 = 0
      · rw [show sl n = 0 by simp [sl, hn], show sl (n + 1) = 3 by unfold sl; omega,
          show cm (n + 1) = cm n by unfold cm; omega]
        funext i; rcases lt_trichotomy i 3 with h | rfl | h <;> simp (disch := omega) [step, spr, if_pos, if_neg]
      · have hq : sl (n + 1) < state (cm n) 0 := by have := lo (cm n) 0; unfold sl; omega
        rw [show sl n = sl (n + 1) + 1 by unfold sl; omega, show cm (n + 1) = cm n + 1 by unfold cm; omega, sn]
        funext i; rcases lt_trichotomy i (sl (n + 1)) with h | rfl | h
        · simp (disch := omega) [step, spr, if_pos, if_neg]
        · simp (disch := omega) [step, spr, if_pos, if_neg]
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
          rcases lt_trichotomy j (state (cm n) 0) with hj | hj | hj <;> simp (disch := omega) [step, spr, if_pos, if_neg]
  have l4 (n : ℕ) (hn : n % 4 = 0) : a n = 3 := by rw [a, ss n]; simp [sl, spr, hn]
  have lO (n : ℕ) (hn : n % 4 ≠ 0) : a n = a (cm n) + 1 := by rw [a, ss n]; simp [spr, a, show 0 < sl n by unfold sl; omega]
  refine ⟨fun m hm => ?_, fun n => ?_⟩
  · induction m, hm using Nat.le_induction with
    | base => exact Set.infinite_of_forall_exists_gt fun k => ⟨4 * (k + 1), l4 _ (by omega), by omega⟩
    | succ m hm ih =>
      refine Set.infinite_of_forall_exists_gt fun k => ?_
      obtain ⟨t, ht, hkt⟩ := Set.infinite_iff_exists_gt.1 ih k
      let n := 4 * (t / 3) + t % 3 + 1
      exact ⟨n, by rw [Set.mem_setOf_eq, lO _ (by dsimp [n]; omega), show cm n = t by dsimp [cm, n]; omega, ht], by dsimp [n]; omega⟩
  · induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n % 4 = 0
      · rw [l4 n hn, b]; split_ifs <;> omega
      · rw [lO n hn, ih _ (by unfold cm; omega)]; conv_rhs => rw [b]
        simp [show ¬ n + 1 ≤ 1 by omega, show (n + 1) % 4 ≠ 1 by omega, show n + 1 - (n + 1 + 3) / 4 = cm n + 1 by unfold cm; omega]
