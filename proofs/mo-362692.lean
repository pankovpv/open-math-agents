import OMAStatements.S_mo_362692
import Mathlib

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_362692.main := by
  intro E _ _ M g h0 _ hlat hsub hmono hcov
  have chain : ∀ n, ∀ c ∈ M, ∀ a ∈ M, c ⊆ a → (a \ c).card ≤ n → g a ≤ g c + (a \ c).card := by
    intro n; induction n with
    | zero =>
      intro c _ a _ hca hn
      have : a = c := subset_antisymm (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (Nat.le_zero.1 hn))) hca
      subst this; simp
    | succ n ih =>
      intro c hc a ha hca hn
      by_cases hEq : c = a
      · subst hEq; simp
      have hss : c ⊂ a := lt_of_le_of_ne hca hEq
      have pos {u v : Finset E} (h : u ⊂ v) : 1 ≤ (v \ u).card :=
        Nat.one_le_iff_ne_zero.2 (by rw [Ne, card_eq_zero, sdiff_eq_empty_iff_subset]; exact h.2)
      by_cases hex : ∃ d ∈ M, c ⊂ d ∧ d ⊂ a
      · obtain ⟨d, hd, hcd, hda⟩ := hex
        have := card_sdiff_of_subset hda.1; have := card_sdiff_of_subset hcd.1
        have := card_sdiff_of_subset hca; have := card_le_card hda.1; have := card_le_card hcd.1
        have := pos hda; have := pos hcd
        have := ih d hd a ha hda.1 (by omega); have := ih c hc d hd hcd.1 (by omega)
        omega
      · rcases hcov c hc a ha hss hex with h | h <;> have := pos hss <;> omega
  let V (a : Finset E) : Set ℕ := {n | ∃ m ∈ M, n = g m + (a \ m).card}
  have hmem a : ∃ m ∈ M, sInf (V a) = g m + (a \ m).card := Nat.sInf_mem (⟨_, ∅, h0, rfl⟩ : (V a).Nonempty)
  have hle a m (hm : m ∈ M) : sInf (V a) ≤ g m + (a \ m).card := Nat.sInf_le ⟨m, hm, rfl⟩
  have hmonof a b (hab : a ⊆ b) : sInf (V a) ≤ sInf (V b) := by
    obtain ⟨m, hm, e⟩ := hmem b
    have := hle a m hm; have := card_le_card (sdiff_subset_sdiff hab (subset_refl m)); omega
  refine ⟨fun a => sInf (V a), fun a ha => le_antisymm (by simpa using hle a a ha) ?_, fun a b => ?_, hmonof, fun a b hab hno => ?_⟩
  · obtain ⟨m, hm, e⟩ := hmem a
    have hi := (hlat a ha m hm).1
    have hb := chain _ (a ∩ m) hi a ha inter_subset_left le_rfl
    have hg := hmono (a ∩ m) hi m hm inter_subset_right
    rw [show a \ (a ∩ m) = a \ m by ext x; simp only [mem_sdiff, mem_inter]; tauto] at hb
    show g a ≤ sInf (V a); omega
  · obtain ⟨m1, hm1, e1⟩ := hmem a; obtain ⟨m2, hm2, e2⟩ := hmem b
    have hl := hlat m1 hm1 m2 hm2
    have i1 := hle (a ∩ b) (m1 ∩ m2) hl.1; have i2 := hle (a ∪ b) (m1 ∪ m2) hl.2
    have i3 := hsub m1 hm1 m2 hm2
    have i4 : ((a ∩ b) \ (m1 ∩ m2)).card + ((a ∪ b) \ (m1 ∪ m2)).card ≤ (a \ m1).card + (b \ m2).card := by
      rw [← card_union_add_card_inter, ← card_union_add_card_inter (a \ m1)]
      exact Nat.add_le_add
        (card_le_card fun x => by simp only [mem_union, mem_sdiff, mem_inter]; tauto)
        (card_le_card fun x => by simp only [mem_union, mem_sdiff, mem_inter]; tauto)
    show sInf (V (a ∩ b)) + sInf (V (a ∪ b)) ≤ sInf (V a) + sInf (V b); omega
  · have := hmonof a b hab.1
    obtain ⟨x, hxb, hxa⟩ := exists_of_ssubset hab
    have hins : insert x a = b := by
      by_contra hneq; exact hno ⟨insert x a, ssubset_insert hxa, lt_of_le_of_ne (insert_subset hxb hab.1) hneq⟩
    obtain ⟨m, hm, e⟩ := hmem a
    have := hle b m hm
    have : (b \ m).card ≤ (a \ m).card + 1 := by
      rw [← hins]
      exact (card_le_card fun y => by simp only [mem_sdiff, mem_insert]; tauto).trans (card_insert_le _ _)
    show sInf (V b) = sInf (V a) ∨ sInf (V b) = sInf (V a) + 1; omega
