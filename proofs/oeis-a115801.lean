import OMAStatements.S_oeis_a115801

open OMA.S_oeis_a115801

private abbrev St := Option (ℕ × ℕ)

private def acc (a b k : ℕ) : St → Prop
  | none => False
  | some (u, v) => a * k + u = clmul b k ^^^ v

private def adv (a b : ℕ) (bit : Fin 2) : St → St
  | none => none
  | some (u, v) =>
    let x := u + a * bit; let y := v ^^^ if bit.val = 1 then b else 0
    if x % 2 = y % 2 then some (x / 2, y / 2) else none

private def fin : St → Bool
  | none => false
  | some (u, v) => u == v

private def rch : List (St × St) := [
  (some (0, 0), some (0, 0)), (some (4, 12), some (7, 9)), (some (2, 6), some (3, 4)),
  (some (6, 10), some (11, 13)), (some (1, 3), none), (some (5, 15), none),
  (some (3, 5), some (5, 6)), (some (7, 9), some (13, 15)), (some (0, 1), none),
  (some (5, 13), none), (some (2, 7), none), (some (7, 11), none), (some (1, 2), none),
  (some (6, 14), none), (some (3, 4), some (6, 7)), (some (8, 8), some (14, 14)),
  (none, none), (some (2, 6), none), (some (7, 10), none), (some (3, 5), none),
  (some (8, 9), none), (some (3, 7), none), (some (4, 4), some (7, 7)), (some (6, 15), none),
  (some (2, 2), some (3, 3)), (some (6, 14), some (11, 10)), (some (1, 1), some (1, 1)),
  (some (5, 13), some (9, 8)), (some (5, 12), some (8, 9))]

private lemma cl : ∀ s ∈ rch, ∀ bit : Fin 2, (adv 9 25 bit s.1, adv 15 19 bit s.2) ∈ rch := by decide
private lemma ag : ∀ s ∈ rch, fin s.1 = fin s.2 := by decide

theorem OMA.solution : type_of% @OMA.S_oeis_a115801.main := fun k => by
  have rb (a b m : ℕ) (hm : m ≠ 0) (s : St) : acc a b m s ↔ acc a b (m / 2) (adv a b ⟨m % 2, by omega⟩ s) := by
    rcases s with _ | ⟨u, v⟩
    · rfl
    · have sp (x y p q : ℕ) : (2 * x + p = (2 * y) ^^^ q) ↔ p % 2 = q % 2 ∧ x + p / 2 = y ^^^ (q / 2) := by
        have hd := @Nat.xor_div_two_pow (2 * y) q 1; have hmod := @Nat.xor_mod_two_pow (2 * y) q 1
        have bits := Nat.div_add_mod ((2 * y) ^^^ q) 2; simp only [Nat.pow_one] at hd hmod
        rw [hd, hmod] at bits
        simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_mod_right, Nat.zero_xor] at bits; omega
      have h : a * m + u = 2 * (a * (m / 2)) + (u + a * (m % 2)) := by
        calc _ = a * (2 * (m / 2) + m % 2) + u := by rw [Nat.div_add_mod]
          _ = _ := by ring
      simp only [acc, adv, clmul.eq_1 b m, dif_neg hm, h]
      rw [Nat.xor_comm (if m % 2 = 1 then b else 0), Nat.xor_assoc, Nat.xor_comm _ v, sp]
      split_ifs <;> simp_all
  have az (a b : ℕ) (s : St) : acc a b 0 s ↔ fin s = true := by rcases s with _ | ⟨u, v⟩ <;> simp [acc, fin, clmul.eq_1 b 0]
  have eqv : ∀ m, ∀ s ∈ rch, acc 9 25 m s.1 ↔ acc 15 19 m s.2 := fun m => by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro s hs; rcases eq_or_ne m 0 with rfl | hm
      · rw [az, az, ag s hs]
      · rw [rb _ _ _ hm, rb 15 19 _ hm]; exact ih (m / 2) (by omega) _ (cl s hs _)
  simpa [acc] using eqv k (some (0, 0), some (0, 0)) (by decide)
