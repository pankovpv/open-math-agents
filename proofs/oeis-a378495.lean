import OMAStatements.S_oeis_a378495
import Mathlib
-- Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was written by Codex.

open OMA.S_oeis_a378495

private lemma z1 {n : ℕ} (p : Equiv.Perm (Fin n)) : p.cycleType.sum = n ↔ ∀ i, p i ≠ i := by
  rw [Equiv.Perm.sum_cycleType]
  simpa only [Fintype.card_fin, Finset.eq_univ_iff_forall, Equiv.Perm.mem_support] using Finset.card_eq_iff_eq_univ p.support

private lemma z2 {s : Multiset ℕ} (hs : s.sum = 0) (hp : ∀ a ∈ s, 2 ≤ a) : s = 0 := by
  by_contra h; obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h
  have := hp a ha; have := Multiset.sum_eq_zero_iff.mp hs a ha; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a378495.main := by
  classical
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  let Z6 (s : Multiset ℕ) := (Finset.univ.filter fun p : Equiv.Perm (Fin (m + 5)) => p.cycleType = s).card
  let Z7 := (Finset.univ.filter fun p : Equiv.Perm (Fin (m + 5)) => ∀ i, p i ≠ i).card
  have Z8 (k : ℕ) (s : Multiset ℕ)
      (hs : ∀ p : Equiv.Perm (Fin (m + 5)), ((∀ i, p i ≠ i) ∧ k ∈ p.cycleType) ↔ p.cycleType = s) :
      T (m + 5) k + Z6 s = Z7 := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun p : Equiv.Perm (Fin (m + 5)) => ∀ i, p i ≠ i) (fun p => k ∈ p.cycleType)
    simp only [Finset.filter_filter] at h; simp_rw [hs] at h; simpa [T, Z6, Z7, Nat.add_comm] using h
  have w3 : T (m + 5) (m + 5) + (m + 4).factorial = Z7 := by
    have h9 : Z6 {m + 5} = (m + 4).factorial := by
      simpa [Z6] using Equiv.Perm.card_of_cycleType_singleton (α := Fin (m + 5)) (n := m + 5) (by omega) (by simp)
    rw [← h9]; refine Z8 (m + 5) {m + 5} fun p => ⟨fun ⟨hd, hm⟩ => ?_, fun h => ⟨(z1 p).mp (by simp [h]), by simp [h]⟩⟩
    obtain ⟨s, he⟩ := Multiset.exists_cons_of_mem hm
    have hs := (z1 p).mpr hd; rw [he, Multiset.sum_cons] at hs
    have w1 : s = 0 := z2 (by omega) fun a ha => Equiv.Perm.two_le_of_mem_cycleType (by rw [he]; simp [ha])
    simpa [w1] using he
  have w4 : T (m + 5) (m + 3) + Z6 {m + 3, 2} = Z7 := by
    refine Z8 (m + 3) {m + 3, 2} fun p => ⟨fun ⟨hd, hm⟩ => ?_, fun h => ⟨(z1 p).mp (by simp [h, Nat.add_assoc]), by simp [h]⟩⟩
    obtain ⟨s, he⟩ := Multiset.exists_cons_of_mem hm
    have hs := (z1 p).mpr hd; rw [he, Multiset.sum_cons] at hs
    have hp : ∀ a ∈ s, 2 ≤ a := fun a ha => Equiv.Perm.two_le_of_mem_cycleType (by rw [he]; simp [ha])
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (show s ≠ 0 by intro h; simp [h] at hs)
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
    have ha2 := hp a (by simp); simp only [Multiset.sum_cons] at hs
    obtain rfl := z2 (show t.sum = 0 by omega) fun b hb => hp b (by simp [hb])
    simpa [show a = 2 by omega] using he
  have w5 : 2 * Z6 {m + 3, 2} = (m + 5) * (m + 4) * (m + 2).factorial := by
    have h10 : Z6 {m + 3, 2} * ((m + 3) * 2) = (m + 5).factorial := by
      simpa [Z6, show m + 3 ≠ 2 by omega, show 2 ≠ m + 3 by omega, show 2 ≤ m + 3 by omega, Nat.add_assoc] using
        Equiv.Perm.card_of_cycleType_mul_eq (Fin (m + 5)) {m + 3, 2}
    refine Nat.mul_left_cancel (by omega : 0 < m + 3) ?_
    calc (m + 3) * (2 * Z6 {m + 3, 2}) = Z6 {m + 3, 2} * ((m + 3) * 2) := by ring
      _ = (m + 5).factorial := h10
      _ = (m + 3) * ((m + 5) * (m + 4) * (m + 2).factorial) := by rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; ring
  have w6 : (m + 4).factorial = (m + 4) * (m + 3) * (m + 2).factorial := by rw [Nat.factorial_succ, Nat.factorial_succ]; ring
  zify at w3 w4 w5 w6; simp only [Nat.reduceSubDiff]; push_cast; nlinarith
