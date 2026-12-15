import OMAStatements.S_oeis_a365965

-- Problem: A365965: Numbers k such that A139315(k) = 0 but k is not in A138511.
-- Upstream: formal-conjectures statements/oeis-a365965.lean:0 (declaration OMA.S_oeis_a365965.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: write k = 2^a p^b r with r prime to 2p. Then d(4pk) = (a+3)(b+2) d(r) and
-- d(k) = (a+1)(b+1) d(r), so d(4pk) = 2 d(k) forces a b = b + 4, i.e. (a,b) = (2,4), (3,2) or
-- (5,1). Then the multiplier 8, 16 or 64 (each smaller than 4p, as p >= 17) already doubles d(k),
-- so 4p k is never the least such multiple and A139315(4p) = 0. And 4p = q1 q2 with q1, q2 prime
-- would make 2p prime.

open OMA.S_oeis_a365965 in
theorem OMA.solution : type_of% @OMA.S_oeis_a365965.main := by
  intro p hp hp13
  have hp2 : p ≠ 2 := by omega
  have hp17 : 17 ≤ p := by by_contra; interval_cases p <;> norm_num at hp
  have hdc (A B r : ℕ) (h2r : Nat.Coprime 2 r) (hpr : Nat.Coprime p r) :
      (2 ^ A * (p ^ B * r)).divisors.card = (A + 1) * ((B + 1) * r.divisors.card) := by
    have h2p := (Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm
    have hpp (q i : ℕ) (hq : q.Prime) : (q ^ i).divisors.card = i + 1 := by
      rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hq]
    rw [Nat.Coprime.card_divisors_mul (Nat.Coprime.mul_right (h2p.pow A B) (h2r.pow_left A)),
      Nat.Coprime.card_divisors_mul (hpr.pow_left B), hpp 2 A Nat.prime_two, hpp p B hp]
  refine ⟨?_, fun ⟨q1, q2, hq1, hq2, _, heq⟩ => ?_⟩
  · unfold A139315; rw [dif_neg]
    rintro ⟨k, hk1, hd, hmin⟩
    have hk0 : k ≠ 0 := by omega
    set k1 := k / 2 ^ k.factorization 2
    have e1 : 2 ^ k.factorization 2 * k1 = k := Nat.ordProj_mul_ordCompl_eq_self k 2
    have c1 : Nat.Coprime 2 k1 := Nat.coprime_ordCompl Nat.prime_two hk0
    have hk10 : k1 ≠ 0 := fun h => hk0 (by rw [h, mul_zero] at e1; exact e1.symm)
    set r := k1 / p ^ k1.factorization p
    have e2 : p ^ k1.factorization p * r = k1 := Nat.ordProj_mul_ordCompl_eq_self k1 p
    have hpr : Nat.Coprime p r := Nat.coprime_ordCompl hp hk10
    have h2r : Nat.Coprime 2 r := c1.coprime_dvd_right (Dvd.intro_left _ e2)
    have hr0 : r ≠ 0 := fun h => hk10 (by rw [h, mul_zero] at e2; exact e2.symm)
    set a := k.factorization 2; set b := k1.factorization p
    have hk : k = 2 ^ a * (p ^ b * r) := by rw [e2, e1]
    rw [hk] at hd hmin
    have hD : 0 < r.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hr0⟩
    have hdk := hdc a b r h2r hpr
    rw [show 4 * p * (2 ^ a * (p ^ b * r)) = 2 ^ (a + 2) * (p ^ (b + 1) * r) by ring,
      hdc (a + 2) (b + 1) r h2r hpr, hdk] at hd
    have hm (c : ℕ) (hc : 2 ^ c < 4 * p) :
        (a + c + 1) * ((b + 1) * r.divisors.card) ≠ 2 * ((a + 1) * ((b + 1) * r.divisors.card)) := by
      have h := hmin (2 ^ c) Nat.one_le_two_pow hc
      rwa [show 2 ^ c * (2 ^ a * (p ^ b * r)) = 2 ^ (a + c) * (p ^ b * r) by ring, hdc (a + c) b r h2r hpr, hdk] at h
    have E : (a + 3) * (b + 2) = 2 * (a + 1) * (b + 1) :=
      Nat.eq_of_mul_eq_mul_right hD (by linarith [hd])
    have hab : a * b = b + 4 := by nlinarith
    have hb1 : 1 ≤ b := by
      by_contra h
      have hb0 : b = 0 := by omega
      rw [hb0] at hab; omega
    have ha2 : 2 ≤ a := by
      rcases Nat.lt_or_ge a 2 with h | h
      · interval_cases a <;> omega
      · exact h
    have hb4 : b ≤ 4 := by have := Nat.mul_le_mul_right b ha2; omega
    have ha5 : a ≤ 5 := by by_contra h; have := Nat.mul_le_mul_right b (show 6 ≤ a by omega); omega
    have hcases : (a = 2 ∧ b = 4) ∨ (a = 3 ∧ b = 2) ∨ (a = 5 ∧ b = 1) := by
      interval_cases a <;> interval_cases b <;> omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hm 3 (by norm_num; omega) (by rw [h1, h2]; ring)
    · exact hm 4 (by norm_num; omega) (by rw [h1, h2]; ring)
    · exact hm 6 (by norm_num; omega) (by rw [h1, h2]; ring)
  · rcases hq1.eq_two_or_odd' with rfl | ⟨s, rfl⟩ <;> rcases hq2.eq_two_or_odd' with rfl | ⟨t, rfl⟩ <;>
      (try ring_nf at heq) <;> omega
