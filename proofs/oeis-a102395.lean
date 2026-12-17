import OMAStatements.S_oeis_a102395

-- Credit: @vavo. The residue-class recurrences follow the proof by @ShoQo.
open OMA.S_oeis_a102395

private def B (r n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), if (n + k) % 3 = r then n.choose k % 2 else 0

theorem OMA.solution : type_of% @OMA.S_oeis_a102395.main := fun n => by
  have l2 (a b : ℕ) : a.choose b % 2 = (a % 2).choose (b % 2) * (a / 2).choose (b / 2) % 2 :=
    @Choose.choose_modEq_choose_mod_mul_choose_div_nat a b 2 ⟨Nat.prime_two⟩
  have s2 (f : ℕ → ℕ) (m : ℕ) : ∑ k ∈ Finset.range (2 * m), f k = ∑ j ∈ Finset.range m, (f (2 * j) + f (2 * j + 1)) := by
    induction m with
    | zero => simp
    | succ m ih => rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
  have be (r m : ℕ) (hr : r < 3) : B r (2 * m) = B (2 * r % 3) m := by
    unfold B; rw [Finset.sum_range_succ, s2, Finset.sum_range_succ]; congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [l2, l2, show 2 * m % 2 = 0 by omega, show 2 * j % 2 = 0 by omega, show (2 * j + 1) % 2 = 1 by omega,
        show 2 * m / 2 = m by omega, show 2 * j / 2 = j by omega]; simp; split_ifs <;> omega
    · rw [l2, show 2 * m % 2 = 0 by omega, show 2 * m / 2 = m by omega]; simp; split_ifs <;> omega
  have bo (r m : ℕ) (hr : r < 3) : B r (2 * m + 1) = B ((2 * r + 1) % 3) m + B ((2 * r + 2) % 3) m := by
    unfold B; rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, s2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [l2, l2, show (2 * m + 1) % 2 = 1 by omega, show 2 * j % 2 = 0 by omega, show (2 * j + 1) % 2 = 1 by omega,
      show (2 * m + 1) / 2 = m by omega, show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega]
    simp; split_ifs <;> omega
  suffices ∃ s, B 0 n = A078008 s ∧ B 1 n = B 2 n ∧ B 1 n + B 2 n = A078008 (s + 1) from
    let ⟨s, hs, _, _⟩ := this; ⟨s, hs⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, by simp [B, A078008]⟩
    obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
    · obtain ⟨s, h0, h1, h2⟩ := ih m (by omega)
      have e0 := be 0 m (by decide); have e1 := be 1 m (by decide); have e2 := be 2 m (by decide)
      norm_num at e0 e1 e2; exact ⟨s, by omega, by omega, by omega⟩
    · obtain ⟨s, h0, h1, h2⟩ := ih m (by omega)
      have e0 := bo 0 m (by decide); have e1 := bo 1 m (by decide); have e2 := bo 2 m (by decide)
      norm_num at e0 e1 e2
      have : A078008 (s + 1 + 1) = A078008 (s + 1) + 2 * A078008 s := rfl
      exact ⟨s + 1, by omega, by omega, by omega⟩
