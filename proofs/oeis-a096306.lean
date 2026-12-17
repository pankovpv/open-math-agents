import OMAStatements.S_oeis_a096306

-- Original Lean proof by @physbuzz.
open OMA.S_oeis_a096306

private def sm (t : ℕ) := t + max ((Nat.digits 10 t).foldl max 0) 1

private lemma tr (k t : ℕ) (hk : 3 ≤ k) (ht : t ≤ 101) : step (10 ^ k + t) = 10 ^ k + sm t := by
  have len : (Nat.digits 10 t).length ≤ 3 := (Nat.digits_length_le_iff (by decide) t).mpr (by norm_num; omega)
  have h := Nat.digits_append_zeroes_append_digits (b := 10) (n := t) (m := 1) (k := k - (Nat.digits 10 t).length) (by decide) (by decide)
  rw [show (Nat.digits 10 t).length + (k - (Nat.digits 10 t).length) = k by omega, Nat.mul_one, Nat.add_comm t] at h
  have zs (m x : ℕ) : (List.replicate m 0).foldl max x = x := by induction m <;> simp [List.replicate_succ, *]
  unfold step sm; rw [← h, List.foldl_append, List.foldl_append, zs]; simp [Nat.add_assoc]

private lemma cr (B n : ℕ) (hn : 0 < n) (hB : n < B + 9) : ∃ j, B ≤ step^[j] n ∧ step^[j] n < B + 9 := by
  by_cases h : B ≤ n
  · exact ⟨0, h, hB⟩
  · have sb : n < step n ∧ step n ≤ n + 9 := by
      have hne : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
      have := Nat.getLast_digit_ne_zero 10 hn.ne'
      have := List.le_max_of_mem (List.getLast_mem hne)
      have := Nat.digits_lt_base (by decide : 1 < 10) (List.max_mem hne)
      rw [step, List.foldl_max_eq_max hne, Nat.zero_max]; omega
    obtain ⟨j, hj, hj'⟩ := cr B (step n) (by omega) (by omega)
    exact ⟨j + 1, by simpa only [Function.iterate_succ_apply] using And.intro hj hj'⟩
termination_by B - n
decreasing_by omega

private lemma sh (k t j : ℕ) (hk : 3 ≤ k) (h : sm^[j] t ≤ 101) : step^[j] (10 ^ k + t) = 10 ^ k + sm^[j] t := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    have le : sm^[j] t ≤ 101 := (Nat.le_add_right _ _).trans h
    rw [ih le, tr k _ hk le, Function.iterate_succ_apply']

theorem OMA.solution : type_of% @OMA.S_oeis_a096306.main := fun n hn => by
  have fs (t : Fin 9) : ∃ i, sm^[i] t.val = 101 := ⟨![19, 18, 17, 18, 16, 19, 17, 16, 15] t, by fin_cases t <;> decide⟩
  have meet (k m : ℕ) (hk : 3 ≤ k) (hm : 0 < m) (hm' : m ≤ 10 ^ k) : ∃ r, step^[r] m = 10 ^ k + 101 := by
    obtain ⟨j, lo, hi⟩ := cr (10 ^ k) m hm (by omega)
    let t : Fin 9 := ⟨step^[j] m - 10 ^ k, by omega⟩
    have eq : step^[j] m = 10 ^ k + t.val := by dsimp [t]; omega
    obtain ⟨i, hit⟩ := fs t
    exact ⟨i + j, by rw [Function.iterate_add_apply, eq, sh k _ i hk (by rw [hit]), hit]⟩
  have big : n + 3 < 10 ^ (n + 3) := Nat.lt_pow_self (by decide)
  obtain ⟨i, hi⟩ := meet (n + 3) n (by omega) hn (by omega)
  obtain ⟨j, hj⟩ := meet (n + 3) 1 (by omega) (by decide) (by omega)
  exact ⟨i, j, hi.trans hj.symm⟩
