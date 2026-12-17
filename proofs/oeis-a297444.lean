import OMAStatements.S_oeis_a297444

/-! The least positive integer of a prescribed ternary down-variation. -/
-- Credit: @STARDUSTLC666

open OMA.S_oeis_a297444 in
theorem OMA.solution : type_of% @OMA.S_oeis_a297444.main := by
  have rc : ∀ n, a (n + 3) = 9 * a (n + 1) + 6 := fun n => by
    induction n with
    | zero => decide
    | succ n ih => change a (n + 3) + 9 * a (n + 2) - 9 * a (n + 1) = 9 * a (n + 2) + 6; omega
  have ap {q t u : ℕ} (hq : 0 < q) (ht : t < 3) (hu : u < 3) :
      downVar (u + 3 * (t + 3 * q)) = (t - u) + (q % 3 - t) + downVar q := by
    unfold downVar
    rw [Nat.digits_add 3 (by decide) u (t + 3 * q) hu (.inr (by omega)),
      Nat.digits_add 3 (by decide) t q ht (.inr hq.ne'),
      Nat.digits_eq_cons_digits_div (by decide : 1 < 3) hq.ne']
    simp only [down]; omega
  rintro (_ | n)
  · exact ⟨1, rfl, ⟨by decide, by decide⟩, fun m hm => hm.1⟩
  · suffices ∃ w : ℕ, (w : ℤ) = a (n + 1) ∧ 0 < w ∧ downVar w = n + 1 ∧ w % 3 = 0 ∧ ∀ m, n + 1 ≤ downVar m → w ≤ m by
      obtain ⟨w, hw, pos, val, _, min⟩ := this; exact ⟨w, hw, ⟨pos, val⟩, fun m hm => min m hm.2.ge⟩
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => exact ⟨3, rfl, by decide, by decide, by decide, fun m h => by
          by_contra! s; exact (not_lt_of_ge h) ((by decide : ∀ i : Fin 3, downVar i < 1) ⟨m, s⟩)⟩
      | 1 => exact ⟨6, rfl, by decide, by decide, by decide, fun m h => by
          by_contra! s; exact (not_lt_of_ge h) ((by decide : ∀ i : Fin 6, downVar i < 2) ⟨m, s⟩)⟩
      | k + 2 =>
        obtain ⟨w, hw, pos, val, last, min⟩ := ih k (by omega)
        refine ⟨9 * w + 6, by rw [rc, ← hw]; push_cast; rfl, by omega, by
          rw [show 9 * w + 6 = 0 + 3 * (2 + 3 * w) by omega, ap pos (by decide) (by decide), last, val]; omega,
          by omega, fun m high => ?_⟩
        have large : 9 ≤ m := by
          by_contra! s; have h := (by decide : ∀ i : Fin 9, downVar i < 3) ⟨m, s⟩; change downVar m < 3 at h; omega
        have gain := ap (q := m / 9) (t := m / 3 % 3) (u := m % 3) (by omega) (by omega) (by omega)
        rw [show m % 3 + 3 * (m / 3 % 3 + 3 * (m / 9)) = m by omega] at gain
        have := min (m / 9) (by omega)
        by_cases same : m / 9 = w
        · rw [same, last, val] at gain; omega
        · omega
