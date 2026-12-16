import OMAStatements.S_oeis_a051195
-- OEIS A051195. Credit: @yuka30240. Earlier proof: Left to Solve PR #7037.

open OMA.S_oeis_a051195 Finset
open scoped Classical

private def dbl (l : ℕ) (b : Finset ℕ) := b ∪ b.image (l + ·)
private def bin (n d : ℕ) : ℚ := (2 * n + d).choose n
private def corr (n : ℕ) : ℚ := if n % 2 = 0 then bin (n / 2) 1 else 0

theorem OMA.solution : type_of% @OMA.S_oeis_a051195.main := by
  have per {n : ℕ} {w : Finset ℕ} : repeated n w ↔ ∃ b ⊆ range (n + 1), n = 2 * b.card ∧ dbl (n + 1) b = w := by
    have c2 (l : ℕ) (b : Finset ℕ) : copies 2 l b = dbl l b := by simp [copies, range_add_one, dbl, biUnion_insert, union_comm]
    constructor
    · rintro ⟨r, l, b, hr, _, hb, hl, hn, rfl⟩
      have h : r ∣ 2 := by simpa using Nat.dvd_sub (⟨l, hl⟩ : r ∣ 2 * n + 2) (dvd_mul_of_dvd_right (⟨_, hn⟩ : r ∣ n) 2)
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      obtain rfl : r = 2 := by omega
      obtain rfl : l = n + 1 := by omega
      exact ⟨b, hb, hn, (c2 _ _).symm⟩
    · rintro ⟨b, hb, hn, rfl⟩
      exact ⟨2, n + 1, b, by decide, by omega, hb, by omega, hn, (c2 _ _).symm⟩
  have cnt (n : ℕ) : (term n : ℚ) = bin n 2 - corr n := by
    let blks := ((range (n + 1)).powersetCard (n / 2)).filter fun _ => n % 2 = 0
    have mb (b : Finset ℕ) : b ∈ blks ↔ b ⊆ range (n + 1) ∧ n = 2 * b.card := by simp only [blks, mem_filter, mem_powersetCard]; grind
    have bij : blks.card = ((words n).filter (repeated n)).card := by
      refine card_nbij (dbl (n + 1)) (fun b hb => ?_) (fun b hb c hc he => ?_) (fun w hw => ?_)
      · obtain ⟨hs, hc⟩ := (mb b).mp hb
        have bd : ∀ i ∈ b, i < n + 1 := by simpa [Finset.subset_iff] using hs
        have dj : Disjoint b (b.image (n + 1 + ·)) := by simp only [disjoint_left, mem_image]; grind
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun i hi => ?_, ?_⟩, per.mpr ⟨b, hs, hc, rfl⟩⟩
        · simp only [dbl, mem_union, mem_image] at hi; simp only [mem_range]; grind
        · rw [dbl, card_union_of_disjoint dj, card_image_of_injective _ (add_right_injective _)]; omega
      · have lo (s : Finset ℕ) (hs : s ∈ blks) : dbl (n + 1) s ∩ range (n + 1) = s := by
          have := ((mb _).mp hs).1; ext i; simp only [dbl, mem_inter, mem_union, mem_image, mem_range]; grind
        rw [← lo b hb, he, lo c hc]
      · obtain ⟨b, hb, hc, he⟩ := per.mp (mem_filter.mp hw).2; exact ⟨b, (mb _).mpr ⟨hb, hc⟩, he⟩
    have part := card_filter_add_card_filter_not (s := words n) (repeated n)
    change _ + term n = _ at part; rw [← bij] at part
    by_cases h : n % 2 = 0
    · simp [blks, h, words, card_powersetCard] at part
      simp only [corr, h, if_true, bin, show 2 * (n / 2) + 1 = n + 1 by omega, eq_sub_iff_add_eq]
      exact_mod_cast (add_comm _ _).trans part
    · simp [blks, h, words, card_powersetCard] at part; simp [corr, h, bin]; exact_mod_cast part
  have st (n d : ℕ) : bin (n + 1) d = ((2 * (n : ℚ) + d + 2) * (2 * n + d + 1)) / ((n + 1) * (n + d + 1)) * bin n d := by
    unfold bin
    rw [Nat.cast_choose ℚ (show n + 1 ≤ 2 * (n + 1) + d by omega), Nat.cast_choose ℚ (show n ≤ 2 * n + d by omega),
      show 2 * (n + 1) + d - (n + 1) = (n + d) + 1 by omega, show 2 * n + d - n = n + d by omega,
      show 2 * (n + 1) + d = (2 * n + d) + 1 + 1 by omega]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; field_simp; ring
  have cst (n : ℕ) : corr (n + 2) = 4 * ((n : ℚ) + 3) / (n + 4) * corr n := by
    obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
    · simp only [corr, show (2 * k + 2) % 2 = 0 by omega, show (2 * k) % 2 = 0 by omega, if_true,
        show (2 * k + 2) / 2 = k + 1 by omega, show (2 * k) / 2 = k by omega, st k 1]
      push_cast; field_simp; ring
    · simp [corr]
  intro k
  simp only [cnt, recurrence, st (k + 3) 2, st (k + 2) 2, st (k + 1) 2, st k 2, cst (k + 2), cst (k + 1), cst k]
  push_cast; field_simp; ring
