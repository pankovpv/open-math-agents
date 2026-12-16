import OMAStatements.S_oeis_a069548

open Finset OMA.S_oeis_a069548 ArithmeticFunction
open scoped ArithmeticFunction.zeta

theorem OMA.solution : type_of% @OMA.S_oeis_a069548.main := fun n hn ho => by
  have h20 : (2 : ZMod 2) = 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have tc (d : ℕ) : (summand d : ZMod 2) = (d : ZMod 2) * (1 + (moebius d : ZMod 2)) := by
    rcases moebius_eq_or d with h | h | h <;> rw [summand, h]
    · rw [show 6 * (d : ℤ) / (2 + 0) = 3 * d by omega]; push_cast; simp [show (3 : ZMod 2) = 1 by decide]
    · rw [show 6 * (d : ℤ) / (2 + 1) = 2 * d by omega]; push_cast; simp [h20, h11]
    · rw [show 6 * (d : ℤ) / (2 + -1) = 6 * d by omega]; push_cast; simp [show (6 : ZMod 2) = 0 by decide, h11]
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have hs : (divisorSum (2 ^ e * m) : ZMod 2) = 1 := by
    obtain ⟨j, hj⟩ := odd_iff_exists_bit1.mp ho; rw [hj]; push_cast; simp [h20]
  have hd : (divisorSum (2 ^ e * m) : ZMod 2) = (m.divisors.card : ZMod 2) + if m = 1 then 1 else 0 := by
    unfold divisorSum; rw [Int.cast_sum]; simp only [tc]
    have hf : (∑ d ∈ (2 ^ e * m).divisors, (d : ZMod 2) * (1 + (moebius d : ZMod 2))) =
        ∑ d ∈ (2 ^ e * m).divisors.filter Odd, (1 + (moebius d : ZMod 2)) := by
      rw [sum_filter]; refine sum_congr rfl fun d _ => ?_
      by_cases ho : Odd d
      · simp [ho, (ZMod.natCast_eq_natCast_iff d 1 2).mpr (Nat.odd_iff.mp ho)]
      · simp [ho, (CharP.cast_eq_zero_iff (ZMod 2) 2 d).mpr (Nat.not_odd_iff_even.mp ho).two_dvd]
    have hod : (2 ^ e * m).divisors.filter Odd = m.divisors := by
      ext d; simp only [mem_filter, Nat.mem_divisors]
      exact ⟨fun ⟨⟨hd, _⟩, ho⟩ => ⟨(ho.coprime_two_right.pow_right _).dvd_of_dvd_mul_left hd, hm.pos.ne'⟩,
        fun ⟨hd, hm0⟩ => ⟨⟨dvd_mul_of_dvd_right hd _, mul_ne_zero (by positivity) hm0⟩, hm.of_dvd_nat hd⟩⟩
    have sm : (∑ d ∈ m.divisors, moebius d) = if m = 1 then 1 else 0 := by rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
    rw [hf, hod, sum_add_distrib, ← Int.cast_sum, sm]; by_cases hm1 : m = 1 <;> simp [hm1]
  rw [hs] at hd
  have h1 : m ≠ 1 := fun he => by simp [he, h11] at hd
  have hOdd : Odd m.divisors.card := Nat.odd_iff.mpr ((ZMod.natCast_eq_natCast_iff _ 1 2).mp (by simpa [h1] using hd.symm))
  rw [Nat.card_divisors hm.pos.ne'] at hOdd
  let u := ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)
  have he : m = u * u := by
    calc m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by simpa only [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hm.pos.ne').symm
      _ = ∏ p ∈ m.primeFactors, (p ^ (m.factorization p / 2)) ^ 2 := prod_congr rfl fun p hp => by
            have := Nat.odd_iff.mp (hOdd.of_dvd_nat (dvd_prod_of_mem _ hp)); rw [← pow_mul, show m.factorization p / 2 * 2 = m.factorization p by omega]
      _ = u * u := by rw [prod_pow, pow_two]
  rcases Nat.even_or_odd e with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact Or.inl ⟨2 ^ v * u, by rw [hv, pow_add, he]; ring⟩
  · exact Or.inr ⟨2 ^ v * u, by rw [hv, pow_succ, mul_comm 2 v, pow_mul, he]; ring⟩
