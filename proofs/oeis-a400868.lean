import OMAStatements.S_oeis_a400868
import Mathlib.Data.Finset.Card
import Mathlib.Order.Monotone.Basic

-- Credit: @simondev-yt-bot.

open OMA.S_oeis_a400868

private def cmap (c : ℕ → ℕ) (s : Position) : Position := (s.1.map c, s.2.map c)

private def strict : Position → Bool
  | (a :: _, b :: _) => decide (a ≠ b)
  | _ => false

private def traceOK : ℕ → Position → Bool
  | 0, _ => true
  | n + 1, s => strict s && traceOK n (move s)

private def cat (r : ℕ) : ℕ := (({6, 19, 50, 86, 99, 120, 126} : Finset ℕ).filter (· < r)).card

private def deal : Position :=
  ([24, 54, 25, 89, 56, 105, 2, 10, 27, 11, 29, 60, 30, 91, 62, 108, 3, 12, 32, 13, 34, 66, 35, 93,
    68, 111, 4, 14, 37, 15, 39, 72, 40, 95, 74, 114, 5, 16, 42, 17, 44, 78, 45, 97, 80, 117, 6, 18,
    47, 19, 49, 84, 50, 99, 86, 120, 7, 100, 20, 127, 87, 101, 102, 128],
   [53, 88, 55, 103, 104, 121, 26, 57, 58, 28, 59, 90, 61, 106, 107, 122, 31, 63, 64, 33, 65, 92, 67,
    109, 110, 123, 36, 69, 70, 38, 71, 94, 73, 112, 113, 124, 41, 75, 76, 43, 77, 96, 79, 115, 116,
    125, 46, 81, 82, 48, 83, 98, 85, 118, 119, 126, 1, 21, 8, 51, 22, 52, 9, 23])

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a400868.main) := by
  have hc : Monotone cat := fun a b hab => Finset.card_le_card fun t ht =>
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2.trans_le hab⟩
  have hadd k t : ∀ s, after (k + t) s = after t (after k s) := by
    induction k with
    | zero => intro s; simp [after]
    | succ k ih => intro s; simpa only [Nat.succ_add, after] using ih (move s)
  have htr k : ∀ s, traceOK k (cmap cat s) = true → cmap cat (after k s) = after k (cmap cat s) ∧ ∀ t < k, live (after t s) = true := by
    induction k with
    | zero => intro s _; simp [after]
    | succ k ih =>
      intro s hs
      have hp : strict (cmap cat s) = true ∧ traceOK k (move (cmap cat s)) = true := by simpa [traceOK] using hs
      have hst : live s = true ∧ cmap cat (move s) = move (cmap cat s) := by
        rcases s with ⟨_ | ⟨a, as⟩, _ | ⟨b, bs⟩⟩
        · simp [cmap, strict] at hp
        · simp [cmap, strict] at hp
        · simp [cmap, strict] at hp
        · have hne : cat a ≠ cat b := by simpa [cmap, strict] using hp.1
          have hcmp : cat b < cat a ↔ b < a :=
            ⟨fun h => lt_of_not_ge fun hba => not_lt_of_ge (hc hba) h, fun h => lt_of_le_of_ne (hc h.le) hne.symm⟩
          by_cases h : b < a <;> simp [live, cmap, move, hcmp, h]
      obtain ⟨hlast, hlive⟩ := ih (move s) (hst.2.symm ▸ hp.2)
      exact ⟨by simpa only [after, hst.2] using hlast, fun t ht => by cases t with | zero => exact hst.1 | succ t => exact hlive t (Nat.lt_of_succ_lt_succ ht)⟩
  have hord : ordinary 128 deal := by unfold ordinary; decide +kernel
  have hst : traceOK 56 (cmap cat deal) = true := by decide +kernel
  have hcy : traceOK 20 (after 56 (cmap cat deal)) = true := by decide +kernel
  have hret : after 20 (after 56 (cmap cat deal)) = after 56 (cmap cat deal) := by decide +kernel
  intro h
  refine (h 128 (by decide)).2 ⟨7, by decide⟩ ⟨deal, hord, fun t => ?_⟩
  obtain ⟨hmap, hlive⟩ := htr 56 deal hst
  by_cases ht : t < 56
  · exact hlive t ht
  · rw [show t = 56 + (t - 56) by omega, hadd]
    have hloop : ∀ u p, cmap cat p = after 56 (cmap cat deal) → live (after u p) = true := fun u => by
      induction u using Nat.strong_induction_on with
      | h u ih =>
        intro p hp
        obtain ⟨hm, hl⟩ := htr 20 p (hp ▸ hcy)
        by_cases hu : u < 20
        · exact hl u hu
        · rw [show u = 20 + (u - 20) by omega, hadd]; exact ih (u - 20) (by omega) _ (by rw [hm, hp, hret])
    exact hloop (t - 56) (after 56 deal) hmap
