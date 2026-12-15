import OMAStatements.S_oeis_a288468
import Mathlib

/-!
# A288468: the bound `-1 < m - a(n)/n` fails at `n = 27` for every `m < 1.77`

The 27th letter 1 of the word stands at position 75, so `a 27 = 75` and `a 27 / 27 > 2.777`.
For `m < 1.77` this gives `m - a 27 / 27 < -1`, against the second part of the statement.

To evaluate `a 27` the word has to be known up to position 75. One pass of the replacement
respects prefixes, so each iterate of odd index is a prefix of the next one (the first of them
by evaluation, the others by applying two passes). Hence the first 324 letters of the word are
those of iterate 7, and the kernel counts the letters 1 among the first 74 of them.
-/

open OMA.S_oeis_a288468

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288468.main) := by
  classical
  have hpre : ∀ n (u v : List ℕ), u.length ≤ n → u <+: v → step u <+: step v := by
    intro n; induction n with
    | zero => intro u _ hu _; obtain rfl : u = [] := List.eq_nil_of_length_eq_zero (by omega); simp [step]
    | succ n ih =>
      rintro u v hu ⟨t, rfl⟩
      match u, hu with
      | [], _ => simp [step]
      | [0], _ =>
        cases t with
        | nil => simp
        | cons y t' => cases y <;> simp [step]
      | 0 :: 0 :: l, hu => simpa [step] using ih l (l ++ t) (by simp at hu; omega) (List.prefix_append l t)
      | 0 :: (y + 1) :: l, hu =>
        simpa [step] using ih ((y + 1) :: l) (((y + 1) :: l) ++ t) (by simp at hu ⊢; omega) (List.prefix_append _ t)
      | 1 :: l, hu => simpa [step] using ih l (l ++ t) (by simp at hu; omega) (List.prefix_append l t)
      | (x + 2) :: l, hu => simpa [step] using ih l (l ++ t) (by simp at hu; omega) (List.prefix_append l t)
  have hch : ∀ k, iter (2 * k + 1) <+: iter (2 * k + 3) := by
    intro k; induction k with
    | zero => decide
    | succ k ih => exact hpre _ _ _ le_rfl (hpre _ _ _ le_rfl ih)
  have hlen : (iter 7).length = 324 := by decide +kernel
  have hst (i : ℕ) (hi : i < 324) (k : ℕ) (hk : 3 ≤ k) : (iter (2 * k + 1)).getD i 0 = (iter 7).getD i 0 := by
    have hf : iter 7 <+: iter (2 * k + 1) := by
      induction k, hk using Nat.le_induction with
      | base => exact List.prefix_rfl
      | succ k _ ih => exact ih.trans (hch k)
    obtain ⟨t, ht⟩ := hf
    rw [← ht]; exact List.getD_append _ _ _ _ (hlen ▸ hi)
  have hW (i : ℕ) (hi : i < 324) : W i = (iter 7).getD i 0 := by
    have hex : ∃ v K, ∀ k, K ≤ k → (iter (2 * k + 1)).getD i 0 = v := ⟨_, 3, hst i hi⟩
    rw [W, dif_pos hex]
    obtain ⟨K, hK⟩ := Classical.choose_spec hex
    rw [← hK (max K 3) (le_max_left _ _), hst i hi (max K 3) (le_max_right _ _)]
  have ha27 : a 27 = 75 := by
    have p74 : W 74 = 1 := by rw [hW 74 (by norm_num)]; decide +kernel
    have hc : Nat.count (fun i => W i = 1) 74 = 26 := by
      rw [Nat.count_eq_card_filter_range, Finset.filter_congr fun x hx => by rw [hW x (by have := Finset.mem_range.mp hx; omega)]]
      decide +kernel
    have hn := Nat.nth_count (p := fun i => W i = 1) p74
    rw [hc] at hn; unfold a; rw [show 27 - 1 = 26 by norm_num, hn]
  rintro ⟨m, ⟨_, hm⟩, _, h⟩
  have h27 := (h 27 (by norm_num)).1
  rw [ha27] at h27; norm_num at h27 hm; linarith
