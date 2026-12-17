import OMAStatements.S_oeis_a395726
import Mathlib

open OMA.S_oeis_a395726

private def tri : ℕ → ℕ
  | 0 => 0
  | g + 1 => tri g + (g + 1)

theorem OMA.solution : type_of% @OMA.S_oeis_a395726.main := fun n k hn => by
  have ftri (g r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ g + 1) : f (tri g + r) = g + 1 := by
    have ht : ∀ m, 2 * tri m = m * m + m := fun m => by induction m with | zero => rfl | succ m ih => simp only [tri]; nlinarith
    have := ht g
    have hlo : 2 * g + 1 ≤ Nat.sqrt (8 * (tri g + r) - 7) := Nat.le_sqrt.mpr (by
      have : (2 * g + 1) * (2 * g + 1) = 4 * (g * g) + 4 * g + 1 := by ring
      omega)
    have hhi : Nat.sqrt (8 * (tri g + r) - 7) < 2 * g + 3 := Nat.sqrt_lt.mpr (by
      have : (2 * g + 3) * (2 * g + 3) = 4 * (g * g) + 12 * g + 9 := by ring
      omega)
    unfold f; omega
  have key : ∀ m g r : ℕ, r ≤ g + 1 → A m (tri g + r) = Nat.stirlingSecond (m + g) g + r * Nat.stirlingSecond (m + g) (g + 1) := fun m => by
    induction m with
    | zero => intro g r _; rw [A, Nat.zero_add, Nat.stirlingSecond_self, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self g), Nat.mul_zero]
    | succ m ihm =>
      intro g; induction g with
      | zero =>
        intro r hr
        rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
        · simp [tri, A]
        · have hf : f 1 = 1 := ftri 0 1 le_rfl le_rfl
          have h1 := ihm 0 1 le_rfl; simp only [tri, Nat.zero_add, Nat.add_zero] at h1 ⊢
          rw [A]; simp only [Nat.zero_add, hf, Nat.sub_self, A, h1, Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_succ_zero]; ring
      | succ g ihg =>
        rintro (_ | r) hr
        · rw [show tri (g + 1) + 0 = tri g + (g + 1) from rfl, ihg (g + 1) le_rfl,
            show m + 1 + (g + 1) = (m + 1 + g) + 1 by ring, Nat.stirlingSecond_succ_succ]; ring
        · have hf : f (tri (g + 1) + (r + 1)) = g + 2 := ftri (g + 1) (r + 1) (by omega) hr
          have e : tri (g + 1) + (r + 1) = (tri (g + 1) + r) + 1 := rfl
          have hsub : tri (g + 1) + r + 1 - (g + 2) = tri g + r := by simp only [tri]; omega
          have h1 := ihg r (by omega); have h2 := ihm (g + 1) (r + 1) hr
          rw [e] at hf h2 ⊢; rw [A, hf, hsub, h1, h2, show m + 1 + (g + 1) = (m + 1 + g) + 1 by ring,
            show m + (g + 1) = m + 1 + g by ring, Nat.stirlingSecond_succ_succ (m + 1 + g) g, Nat.stirlingSecond_succ_succ (m + 1 + g) (g + 1)]; ring
  have decomp : ∀ j : ℕ, 1 ≤ j → ∃ g r, 1 ≤ r ∧ r ≤ g + 1 ∧ j = tri g + r := fun j => by
    induction j with
    | zero => omega
    | succ j ih =>
      intro _; rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact ⟨0, 1, le_rfl, le_rfl, rfl⟩
      · obtain ⟨g, r, h1, h2, rfl⟩ := ih hj
        rcases Nat.lt_or_ge r (g + 1) with h | h
        · exact ⟨g, r + 1, by omega, by omega, rfl⟩
        · exact ⟨g + 1, 1, le_rfl, by omega, by simp only [tri]; omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction k with
  | zero => simp [A]
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih]
    obtain ⟨g, r, h1, h2, hk⟩ := decomp (k + 1) (by omega)
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have hf : f (k + 1) = g + 1 := hk ▸ ftri g (s + 1) h1 h2
    rw [hf, hk, key (m + 1) g (s + 1) h2, show k = tri g + s by omega, key (m + 1) g s (by omega), show m + 1 + (g + 1) - 1 = m + 1 + g by omega]; ring
