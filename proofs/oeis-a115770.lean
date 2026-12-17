import OMAStatements.S_oeis_a115770
open OMA.S_oeis_a115770

private abbrev St := Option (ℕ × ℕ)

private def acc (a b k : ℕ) : St → Prop
  | none => False
  | some (u, v) => a * k + u = clmul b k ^^^ v

private def adv (a b : ℕ) (bit : Fin 2) : St → St
  | none => none
  | some (u, v) =>
    let x := u + a * bit; let y := v ^^^ if bit.val = 1 then b else 0
    if x % 2 = y % 2 then some (x / 2, y / 2) else none

private lemma sp (a b x y : ℕ) : (2 * a + x = (2 * b) ^^^ y) ↔ x % 2 = y % 2 ∧ a + x / 2 = b ^^^ (y / 2) := by
  have hd := @Nat.xor_div_two_pow (2 * b) y 1; have hm := @Nat.xor_mod_two_pow (2 * b) y 1
  have bits := Nat.div_add_mod ((2 * b) ^^^ y) 2
  simp only [Nat.pow_one] at hd hm; rw [hd, hm] at bits
  simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_mod_right, Nat.zero_xor] at bits; omega

private lemma rb (a b k : ℕ) (hk : k ≠ 0) (s : St) : acc a b k s ↔ acc a b (k / 2) (adv a b ⟨k % 2, by omega⟩ s) := by
  rcases s with _ | ⟨u, v⟩
  · rfl
  · have h : a * k + u = 2 * (a * (k / 2)) + (u + a * (k % 2)) := by
      calc _ = a * (2 * (k / 2) + k % 2) + u := by rw [Nat.div_add_mod]
        _ = _ := by ring
    simp only [acc, adv, clmul.eq_1 b k, dif_neg hk, h]
    rw [Nat.xor_comm (if k % 2 = 1 then b else 0), Nat.xor_assoc, Nat.xor_comm _ v, sp]
    split_ifs <;> simp_all

private def fin : St → Bool
  | none => false
  | some (u, v) => u == v

private def R : List (St × St) := [
  (some (0,0), some (0,0)), (some (3,5), some (2,6)), (some (1,2), some (1,3)),
  (some (5,7), some (3,5)), (none, some (0,1)), (none, some (3,7)),
  (some (2,3), some (1,2)), (some (6,6), some (4,4)), (none, none),
  (none, some (1,3)), (none, some (4,5)), (some (3,3), some (2,2)),
  (some (1,1), some (1,1)), (some (5,4), some (3,7)), (some (4,5), some (3,6))]

private lemma cl : ∀ s ∈ R, ∀ bit : Fin 2, (adv 7 11 bit s.1, adv 5 13 bit s.2) ∈ R := by decide
private lemma ag : ∀ s ∈ R, fin s.1 = fin s.2 := by decide

private lemma eqv (k : ℕ) : ∀ s ∈ R, acc 7 11 k s.1 ↔ acc 5 13 k s.2 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s hs
    by_cases hk : k = 0
    · subst k
      have az (a b : ℕ) (t : St) : acc a b 0 t ↔ fin t = true := by rcases t with _ | ⟨_, _⟩ <;> simp [acc, fin, clmul.eq_1 b 0]
      rw [az, az, ag s hs]
    · rw [rb _ _ _ hk, rb 5 13 _ hk]; exact ih (k / 2) (by omega) _ (cl s hs _)

theorem OMA.solution : type_of% @OMA.S_oeis_a115770.main := fun k => by
  simpa [acc] using eqv k (some (0, 0), some (0, 0)) (by decide)
