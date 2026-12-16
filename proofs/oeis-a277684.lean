import OMAStatements.S_oeis_a277684
import Mathlib

open OMA.S_oeis_a277684

private lemma iter2 (m i : ℕ) : collatz^[i + 1] (2 * m) = collatz^[i] m := by
  rw [Function.iterate_succ_apply, show collatz (2 * m) = m by unfold collatz; rw [if_pos (by omega)]; omega]

private lemma steps2 (m : ℕ) (_ : 1 ≤ m) : steps (2 * m) = steps m + 1 := by
  classical
  unfold steps
  by_cases h : ∃ i, collatz^[i] m = 1
  · have h' : ∃ i, collatz^[i] (2 * m) = 1 := let ⟨i, hi⟩ := h; ⟨i + 1, by rwa [iter2]⟩
    rw [dif_pos h, dif_pos h', show Nat.find h' = Nat.find h + 1 from (Nat.find_eq_iff h').2
      ⟨by rw [iter2]; exact Nat.find_spec h, fun j hj => by
        rcases j with _ | j
        · simp
        · rw [iter2]; exact Nat.find_min h (by omega)⟩]; rfl
  · have h' : ¬ ∃ i, collatz^[i] (2 * m) = 1 := by
      rintro ⟨_ | i, hi⟩
      · simp at hi
      · exact h ⟨i, by rwa [iter2] at hi⟩
    rw [dif_neg h, dif_neg h']; rfl

private lemma halve (n k : ℕ) (hk : 1 ≤ k) (h : RunLength (n + 1) (2 ^ (k + 1) - 1)) : RunLength n (2 ^ k - 1) := by
  obtain ⟨_, hrun, hend⟩ := h
  have hk2 : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
  have hn1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [pow_succ, pow_succ] at hrun hend
  unfold RunLength; generalize 2 ^ k = K at *; generalize 2 ^ n = N at *
  have h2 := hrun 2 (by omega) (by omega)
  have eq2 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : steps (2 * a) = steps (2 * b) ↔ steps a = steps b := by
    rw [steps2 a ha, steps2 b hb]; exact ⟨fun h => ENat.add_left_injective_of_ne_top ENat.one_ne_top h, congrArg (· + 1)⟩
  refine ⟨by omega, fun i hi1 hi2 => ?_, fun hc => hend ?_⟩
  · have hi := hrun (2 * i) (by omega) (by omega); rw [← h2, show N * 2 + 2 * i = 2 * (N + i) by ring,
      show N * 2 + 2 = 2 * (N + 1) by ring] at hi
    exact (eq2 _ _ (by omega) (by omega)).1 hi
  · rw [← h2, show N * 2 + (K * 2 - 1) + 1 = 2 * (N + (K - 1) + 1) by omega, show N * 2 + 2 = 2 * (N + 1) by ring]
    exact (eq2 _ _ (by omega) (by omega)).2 hc

theorem OMA.solution : type_of% @OMA.S_oeis_a277684.main := by
  classical
  have ne23 : steps 2 ≠ steps 3 := by
    have h1 : steps 1 = 0 := by unfold steps; have h : ∃ i, collatz^[i] 1 = 1 := ⟨0, rfl⟩; rw [dif_pos h, (Nat.find_eq_zero h).2 rfl]; rfl
    have h2 : steps 2 = 1 := by simpa [h1] using steps2 1 le_rfl
    rw [h2]; intro h; unfold steps at h
    by_cases hh : ∃ i, collatz^[i] 3 = 1
    · rw [dif_pos hh] at h; have := Nat.find_spec hh; rw [show Nat.find hh = 1 by exact_mod_cast h.symm] at this; revert this; decide
    · rw [dif_neg hh] at h; simp at h
  have pred (k' k : ℕ) (hk : 1 ≤ k) (h : RunLength k' (2 ^ (k + 1) - 1)) : 1 ≤ k' ∧ RunLength (k' - 1) (2 ^ k - 1) := by
    rcases k' with _ | j
    · obtain ⟨_, hrun, _⟩ := h; have : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
      rw [pow_succ] at hrun; exact absurd (hrun 2 (by omega) (by omega)).symm ne23
    · exact ⟨by omega, halve j k hk h⟩
  have desc (d : ℕ) : ∀ m k', 1 ≤ m → RunLength k' (2 ^ (m + d + 1) - 1) → ∃ j < k', RunLength j (2 ^ m - 1) := by
    induction d with
    | zero => intro m k' hm h; obtain ⟨h1, h2⟩ := pred k' m hm h; exact ⟨k' - 1, by omega, h2⟩
    | succ d ih => intro m k' hm h; obtain ⟨h1, h2⟩ := pred k' (m + d + 1) (by omega) h
                   obtain ⟨j, hj, hr⟩ := ih m (k' - 1) hm h2; exact ⟨j, by omega, hr⟩
  intro m n k k' hm hmn hk hk'
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d + 1 := ⟨n - m - 1, by omega⟩
  obtain ⟨j, hj, hr⟩ := desc d m k' hm hk'.1
  by_contra hc; exact hk.2 j (by omega) hr
