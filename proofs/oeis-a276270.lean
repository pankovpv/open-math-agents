import OMAStatements.S_oeis_a276270

open OMA.S_oeis_a276270 Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a276270.main) := by
  intro h
  let P : ℤ[X] := (X ^ 2 + 1) ^ 2
  have hP : 1 ≤ P.natDegree := by
    have hd : (X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by
      rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]; simp
    simp [P, natDegree_pow, hd]
  obtain ⟨N, _, hc⟩ := h.2.1 P P hP hP
  have hpr : ∃ p, p.Prime ∧ N < p ∧ p % 4 = 3 := by
    let w := 4 * N.factorial - 1
    have hn := Nat.factorial_pos N
    have hw : w % 4 = 3 := by dsimp [w]; omega
    by_contra! hall
    have hu (p : ℕ) (hp : p ∈ w.primeFactorsList) : p % 4 = 1 := by
      have hprime := Nat.prime_of_mem_primeFactorsList hp
      have hd : p ∣ w := Nat.dvd_of_mem_primeFactorsList hp
      have hgt : N < p := by
        by_contra! hle
        have := Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.dvd_factorial hprime.pos hle) 4) hd
        rw [show 4 * N.factorial - w = 1 by dsimp [w]; omega] at this
        exact hprime.ne_one (Nat.dvd_one.1 this)
      obtain ⟨j, hj⟩ := hprime.odd_of_ne_two (by rintro rfl; omega)
      have := hall p hprime hgt; omega
    have hp : ∀ l : List ℕ, (∀ q ∈ l, q % 4 = 1) → l.prod % 4 = 1 := fun l => by
      induction l with
      | nil => intro _; decide
      | cons q l ih => intro h; rw [List.prod_cons, Nat.mul_mod, h q (by simp), ih fun r hr => h r (by simp [hr])]
    have := hp w.primeFactorsList hu
    rw [Nat.prod_primeFactorsList (by omega)] at this; omega
  obtain ⟨p, hp, hnp, hm⟩ := hpr
  letI : Fact p.Prime := ⟨hp⟩
  have ns (x : ZMod p) (hx : x ^ 2 = -1) : False := by
    have htwo : (2 : ZMod p) ≠ 0 := fun hz => by
      have := Nat.le_of_dvd two_pos ((CharP.cast_eq_zero_iff (ZMod p) p 2).1 hz); omega
    have hf := ZMod.pow_card_sub_one_eq_one (show x ≠ 0 by rintro rfl; norm_num at hx)
    rw [show p - 1 = 2 * (p / 2) by omega, pow_mul, hx, show p / 2 = 2 * (p / 4) + 1 by omega, pow_succ, pow_mul] at hf
    simp at hf; exact htwo (by linear_combination -hf)
  obtain ⟨x, _, y, _, hs⟩ := hc p hp hnp 0
  let A : ZMod p := (x : ZMod p) ^ 2 + 1
  let B : ZMod p := (y : ZMod p) ^ 2 + 1
  have he : A ^ 2 + B ^ 2 = 0 := by simpa [P, A, B] using hs
  by_cases hb : B = 0
  · exact ns y (by change (y : ZMod p) ^ 2 + 1 = 0 at hb; linear_combination hb)
  · exact ns (A / B) (by rw [div_pow, div_eq_iff (pow_ne_zero 2 hb)]; linear_combination he)
