import OMAStatements.S_oeis_a270753

open OMA.S_oeis_a270753

theorem OMA.solution : type_of% @OMA.S_oeis_a270753.main := by
  have tp : ∀ {p : ℕ}, p.Prime → ∀ x, (p * x).totient ≤ (p - 1) * x := fun {p} hp x => by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases hx : x = 0
      · simp [hx]
      by_cases hd : p ∣ x
      · obtain ⟨y, rfl⟩ := hd
        have hyx : y < p * y := by have := hp.two_le; have : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; exact hx rfl); nlinarith
        rw [Nat.totient_mul_of_prime_of_dvd hp ⟨y, rfl⟩]
        simpa [Nat.mul_left_comm] using Nat.mul_le_mul_left p (ih y hyx)
      · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]; exact Nat.mul_le_mul_left _ (Nat.totient_le x)
  have w90 : admissible 90 2 101 := ⟨by decide, by decide, by decide, 13, by decide, by decide⟩
  have f90 : firstPrime 90 = 2 := IsLeast.csInf_eq ⟨⟨101, w90⟩, fun _ ⟨_, h⟩ => h.1.two_le⟩
  have ha90 : a 90 = 101 := by
    rw [a, f90]; refine IsLeast.csInf_eq ⟨w90, fun q hq => ?_⟩
    by_contra! hlt; obtain ⟨_, hp, h2, r, hr, he⟩ := hq
    exact (by decide +kernel : ∀ q : Fin 101, q.1.Prime → 2 < q.1 → ¬ (2 + q.1 - 90).Prime) ⟨q, hlt⟩ hp h2 (show 2 + q - 90 = r by omega ▸ hr)
  have hi89 : inverseTotient 89 = 97 := IsLeast.csInf_eq ⟨by decide +kernel, fun w hw => by
    by_contra! hlt; exact (Nat.not_lt_of_ge hw) ((by decide +kernel : ∀ w : Fin 97, w.1.totient < 89) ⟨w, hlt⟩)⟩
  refine ⟨fun h => by have := h 90 (by decide); change a 90 = inverseTotient 89 at this; rw [ha90, hi89] at this; contradiction, f90, w90, ha90, hi89, fun B => ?_⟩
  obtain ⟨l, hlarge, hl, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (B + 80) (by decide : 210 ≠ 0) (by decide : Nat.Coprime 209 210)
  have hmod' : l % 210 = 209 := hmod
  have hinv : inverseTotient (l - 7 - 1) = l := IsLeast.csInf_eq ⟨by change l - 7 - 1 ≤ l.totient; rw [Nat.totient_prime hl]; omega, fun w hw => by
    change l - 7 - 1 ≤ w.totient at hw; by_contra! hlt
    have hsm : w.totient < l - 8 := by
      by_cases hs : w ≤ l - 8
      · by_cases hw1 : 1 < w
        · exact (Nat.totient_lt w hw1).trans_le hs
        · have := Nat.totient_le w; omega
      have hdvd (p : ℕ) (hp : p.Prime) (hd : p ∣ w) (hb : (p - 1) * (w / p) < l - 8) : w.totient < l - 8 := by
        obtain ⟨k, rfl⟩ := hd; have := tp hp k; rw [Nat.mul_div_cancel_left _ hp.pos] at hb; omega
      by_cases h2 : 2 ∣ w
      · exact hdvd 2 Nat.prime_two h2 (by omega)
      have : w = l - 2 ∨ w = l - 4 ∨ w = l - 6 := by omega
      rcases this with rfl | rfl | rfl
      · exact hdvd 3 Nat.prime_three (by omega) (by omega)
      · exact hdvd 5 (by decide) (by omega) (by omega)
      · exact hdvd 7 (by decide) (by omega) (by omega)
    omega⟩
  refine ⟨l - 7, by omega, by omega, by rw [hinv]; exact hl, by rw [hinv]; omega, fun p hp => ?_⟩
  rw [hinv] at hp; obtain ⟨hpp, _, _, r, hpr, he⟩ := hp; change l - 7 + r = p + l at he
  rcases hpp.eq_two_or_odd with h | h <;> rcases hpr.eq_two_or_odd with h' | h' <;> try omega
  exact (by decide : ¬ Nat.Prime 9) ((show r = 9 by omega) ▸ hpr)
