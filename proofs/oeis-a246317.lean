import OMAStatements.S_oeis_a246317
import Mathlib

open OMA.S_oeis_a246317

private def Good (r : ℕ) : Prop := ∀ m, m ≠ 3 → m ≠ 5 → m ≠ 7 → m ≠ 9 → r.testBit m = (324 : ℕ).testBit m
private def InvC (t : ℕ) (S : Finset (ℤ × ℤ)) : Prop := ∀ p ∈ S, (p.1 + p.2 + (t : ℤ)) % 2 = 0

private lemma ns {p q : ℤ × ℤ} (h : q ∈ nbrs p) : q.1 + q.2 = p.1 + p.2 + 1 ∨ q.1 + q.2 = p.1 + p.2 - 1 := by
  simp only [nbrs, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at h; omega

private lemma seq (r : ℕ) (hr : Good r) (t : ℕ) : stage r t = stage 324 t ∧ InvC t (stage 324 t) := by
  induction t with
  | zero => exact ⟨rfl, by simp [InvC, stage]⟩
  | succ t ih =>
    have hs (s : ℕ) : stage s (t + 1) = step s (stage s t) := Function.iterate_succ_apply' _ _ _
    rw [hs, hs, ih.1]
    refine ⟨Finset.filter_congr fun p _ => by
      have cz (hp : p ∈ stage 324 t) : (nbrs p ∩ stage 324 t).card = 0 := by
        by_contra h
        obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
        rw [Finset.mem_inter] at hq
        have := ih.2 q hq.2; have := ih.2 p hp; have := ns hq.1; omega
      rw [hr] <;> by_cases hp : p ∈ stage 324 t <;> simp [hp, cz] <;> omega, fun p hp => ?_⟩
    obtain ⟨_, hb⟩ := Finset.mem_filter.mp hp
    have hk : 0 < (nbrs p ∩ stage 324 t).card := by
      by_contra hn; rw [show (nbrs p ∩ stage 324 t).card = 0 by omega] at hb
      split at hb <;> exact absurd hb (by decide)
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hk
    rw [Finset.mem_inter] at hq
    have := ih.2 q hq.2; have := ns hq.1; push_cast; omega

private lemma gm (r : ℕ) (hr : r ∈ ({332, 356, 364, 452, 460, 484, 492, 836, 844, 868, 876, 964, 972, 996, 1004} : Finset ℕ)) : Good r := by
  have gl (r : ℕ) (hr : r < 1024) (h : ∀ m < 10, m ≠ 3 → m ≠ 5 → m ≠ 7 → m ≠ 9 → r.testBit m = (324 : ℕ).testBit m) : Good r := fun m h3 h5 h7 h9 => by
    by_cases hm : m < 10
    · exact h m hm h3 h5 h7 h9
    · have h2 : (1024 : ℕ) ≤ 2 ^ m := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 10 ≤ m by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hr h2), Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num) h2)]
  fin_cases hr <;> exact gl _ (by norm_num) (by decide)

theorem OMA.solution : type_of% @OMA.S_oeis_a246317.main := fun r hr n => by
  change (stage r (2 ^ n - 1)).card = (stage 452 (2 ^ n - 1)).card
  rw [(seq r (gm r hr) _).1, (seq 452 (gm 452 (by decide)) _).1]
