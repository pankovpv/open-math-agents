import OMAStatements.S_oeis_a182088

-- Credit: @agchua.

open OMA.S_oeis_a182088

theorem OMA.solution : type_of% @OMA.S_oeis_a182088.main := by
  have kor c p (hp : p.Prime) (hpc : p ∣ c) (hdiv : p - 1 ∣ c - 1) b (hb : Nat.Coprime b c) :
      b ^ (c - 1) ≡ 1 [MOD p] := by
    obtain ⟨t, ht⟩ := hdiv
    rw [ht, pow_mul]
    simpa [Nat.totient_prime hp] using (Nat.ModEq.pow_totient (hb.coprime_dvd_right hpc)).pow t
  have comb {x a q} (h1 : x ≡ 1 [MOD a]) (h2 : x ≡ 1 [MOD q]) (h3 : Nat.Coprime a q) : x ≡ 1 [MOD a * q] :=
    (Nat.modEq_and_modEq_iff_modEq_mul h3).1 ⟨h1, h2⟩
  refine ⟨fun n hn ⟨h1, h2, h3, h4⟩ => ?_, ⟨2, by norm_num, ?_, fun ⟨_, _, h3, _⟩ => by norm_num at h3⟩⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e1 : 30 * (m + 1) - 29 = 30 * m + 1 := by omega
    have e2 : 60 * (m + 1) - 59 = 60 * m + 1 := by omega
    have e3 : 90 * (m + 1) - 89 = 90 * m + 1 := by omega
    have e4 : 180 * (m + 1) - 179 = 180 * m + 1 := by omega
    rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4
    have hm : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; norm_num at h1)
    let p1 := 30 * m + 1; let p2 := 60 * m + 1; let p3 := 90 * m + 1; let p4 := 180 * m + 1
    let K := 6 * (30 * m) ^ 3 + 12 * (30 * m) ^ 2 + 235 * m + 2
    have hsub : p1 * p2 * p3 * p4 - 1 = 180 * m * K := Nat.sub_eq_of_eq_add (by dsimp [p1, p2, p3, p4, K]; ring)
    rw [show C (m + 1) = p1 * p2 * p3 * p4 by unfold C; rw [e1, e2, e3, e4]]
    have c12 := (Nat.coprime_primes h1 h2).2 (by omega)
    have c13 := (Nat.coprime_primes h1 h3).2 (by omega)
    have c14 := (Nat.coprime_primes h1 h4).2 (by omega)
    have c23 := (Nat.coprime_primes h2 h3).2 (by omega)
    have c24 := (Nat.coprime_primes h2 h4).2 (by omega)
    have c34 := (Nat.coprime_primes h3 h4).2 (by omega)
    refine ⟨Nat.lt_of_lt_of_le (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1.two_le h2.two_le) h3.two_le) h4.two_le),
      by rw [show p1 * p2 * p3 * p4 = p1 * (p2 * p3 * p4) by ring]
         exact Nat.not_prime_mul h1.one_lt.ne' fun h => by
           have := Nat.mul_le_mul (Nat.mul_le_mul h2.two_le h3.two_le) h4.two_le; change _ ≤ p2 * p3 * p4 at this; omega,
      fun b hb => comb (comb (comb
        (kor _ p1 h1 ⟨p2 * p3 * p4, by ring⟩ (by rw [hsub, Nat.add_sub_cancel]; exact ⟨6 * K, by ring⟩) b hb)
        (kor _ p2 h2 ⟨p1 * p3 * p4, by ring⟩ (by rw [hsub, Nat.add_sub_cancel]; exact ⟨3 * K, by ring⟩) b hb) c12)
        (kor _ p3 h3 ⟨p1 * p2 * p4, by ring⟩ (by rw [hsub, Nat.add_sub_cancel]; exact ⟨2 * K, by ring⟩) b hb) (c13.mul_left c23))
        (kor _ p4 h4 ⟨p1 * p2 * p3, by ring⟩ (by rw [hsub, Nat.add_sub_cancel]; exact ⟨K, by ring⟩) b hb) ((c14.mul_left c24).mul_left c34)⟩
  · rw [show C 2 = 31146661 by unfold C; norm_num]
    refine ⟨by norm_num, by norm_num, fun b hb => ?_⟩
    have e := comb (comb (comb (comb
      (kor 31146661 7 (by norm_num) (by norm_num) (by norm_num) b hb)
      (kor 31146661 13 (by norm_num) (by norm_num) (by norm_num) b hb) (by decide))
      (kor 31146661 31 (by norm_num) (by norm_num) (by norm_num) b hb) (by decide))
      (kor 31146661 61 (by norm_num) (by norm_num) (by norm_num) b hb) (by decide))
      (kor 31146661 181 (by norm_num) (by norm_num) (by norm_num) b hb) (by decide)
    rwa [show 7 * 13 * 31 * 61 * 181 = 31146661 by norm_num] at e
