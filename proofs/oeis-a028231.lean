import OMAStatements.S_oeis_a028231

-- Statement @adamghaida; first formalization @sergevzhukov-pixel (#16707).

open Pell Pell.Solution₁ OMA.S_oeis_a028231

theorem OMA.solution : type_of% @OMA.S_oeis_a028231.main := fun n => by
  let e : Solution₁ 3 := mk 2 1 (by norm_num)
  have fund : IsFundamental e := ⟨by decide, by decide, fun {b} hb => by change 2 ≤ b.x; omega⟩
  have par : ∀ m : ℕ, (e ^ m).x % 2 = ((m : ℤ) + 1) % 2 ∧ (e ^ m).y % 2 = (m : ℤ) % 2 := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, x_mul, y_mul]; change ((e ^ m).x * 2 + 3 * ((e ^ m).y * 1)) % 2 = _ ∧ ((e ^ m).x * 1 + (e ^ m).y * 2) % 2 = _; push_cast; omega
  let P (k : ℕ) : Solution₁ 3 := e ^ (2 * k + 1)
  let f (k : ℕ) : ℕ := ((3 * (P k).y - 1) / 2).toNat
  have fy (k : ℕ) : 2 * (f k : ℤ) + 1 = 3 * (P k).y := by
    have := (par (2 * k + 1)).2; have := y_pow_succ_pos fund.x_pos fund.2.1 (2 * k)
    dsimp [f, P] at *; rw [Int.toNat_of_nonneg (by omega)]; omega
  have mono : StrictMono f := fun i j hij => by
    have h := fund.y_strictMono (show ((2 * i + 1 : ℕ) : ℤ) < ((2 * j + 1 : ℕ) : ℤ) by omega)
    simp only [zpow_natCast] at h; have := fy i; have := fy j; change (P i).y < (P j).y at h; omega
  have terms (k : ℕ) : IsTerm k ↔ ∃ m, f m = k := by
    constructor
    · rintro ⟨hd, t, ht⟩
      have H : k ^ 2 + k + 1 = 3 * t ^ 2 := by have := Nat.div_mul_cancel hd; rw [ht] at this; nlinarith
      have hh : 3 ∣ (2 * k + 1) ^ 2 + 3 := ⟨4 * t ^ 2, by nlinarith⟩
      obtain ⟨s, hs⟩ : 3 ∣ 2 * k + 1 := (by decide : Nat.Prime 3).dvd_of_dvd_pow (by simpa using Nat.dvd_sub hh (dvd_refl 3))
      have E : (2 * (t : ℤ)) ^ 2 - 3 * (s : ℤ) ^ 2 = 1 := by
        have : (k : ℤ) ^ 2 + k + 1 = 3 * (t : ℤ) ^ 2 := by exact_mod_cast H
        have h' : 2 * (k : ℤ) + 1 = 3 * (s : ℤ) := by exact_mod_cast hs
        nlinarith [congrArg (fun z : ℤ => z ^ 2) h']
      let b : Solution₁ 3 := mk (2 * t) s E
      have ht0 : 0 < t := by by_contra! h; interval_cases t; simp at H
      obtain ⟨m, hm⟩ := fund.eq_pow_of_nonneg (a := b) (by dsimp [b]; positivity) (by simp [b])
      have hx := congrArg Solution₁.x hm; have hy := congrArg Solution₁.y hm; simp [b] at hx hy
      have hpar := (par m).1; rw [← hx] at hpar
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = 2 * j + 1 := ⟨m / 2, by omega⟩
      exact ⟨j, by have := fy j; change (s : ℤ) = (P j).y at hy; omega⟩
    · rintro ⟨j, rfl⟩
      have hx := (par (2 * j + 1)).1; have hp : 0 < (P j).x := x_pow_pos fund.x_pos _
      let t := ((P j).x / 2).toNat
      have ht : 2 * (t : ℤ) = (P j).x := by dsimp [t, P] at *; push_cast at hx; rw [Int.toNat_of_nonneg (by omega)]; omega
      have H := (P j).prop; have h := fy j
      have E : f j ^ 2 + f j + 1 = 3 * t ^ 2 := Int.ofNat_inj.mp (by push_cast; nlinarith [congrArg (fun z : ℤ => z ^ 2) ht, congrArg (fun z : ℤ => z ^ 2) h])
      exact ⟨⟨t ^ 2, E⟩, t, by rw [E, Nat.mul_div_cancel_left _ (by decide)]; ring⟩
  have enum (k : ℕ) : a k = f k := by
    have hi : (Set.ofPred IsTerm).Infinite := (Set.ext terms : Set.ofPred IsTerm = Set.range f) ▸ Set.infinite_range_of_injective mono.injective
    have h := Nat.nth_comp_of_strictMono (n := k) (p := IsTerm) mono (fun j hj => (terms j).1 hj) fun h => (hi h).elim
    rw [Nat.nth_of_forall fun i _ => (terms (f i)).2 ⟨i, rfl⟩] at h; exact h.symm
  have step (k : ℕ) : P (k + 1) = P k * e ^ 2 := by dsimp [P]; rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, pow_add]
  have xx : (e ^ 2).x = 7 := by decide
  have yy : (e ^ 2).y = 4 := by decide
  have h0 := fy n; have h1 := fy (n + 1); have h2 := fy (n + 2); have h3 := fy (n + 3)
  simp only [step, x_mul, y_mul, xx, yy] at h1 h2 h3; simp only [enum]; linarith
