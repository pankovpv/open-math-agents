import OMAStatements.S_oeis_a045576

/-! Robert Israel's conjecture for A045576. This proof follows the largest-prime
descent in the Lean proof first submitted by cclyles. The earlier shorter-proof
submission is by colorcatalyst. -/

open OMA.S_oeis_a045576

theorem OMA.solution : type_of% @OMA.S_oeis_a045576.main := fun k hk hk1 => by
  unfold IsTerm at hk
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  obtain ⟨p, hpMem, lrg⟩ := Finset.exists_max_image k.primeFactors id (Nat.nonempty_primeFactors.mpr (by omega))
  obtain ⟨hpp, ⟨m, rfl⟩, _⟩ := Nat.mem_primeFactors.mp hpMem
  refine ⟨p, m, hpp, ?_, rfl⟩
  have hm0 : m ≠ 0 := by rintro rfl; simp at hk0
  have ex2 : ¬ 2 ∣ p * m := fun hd => by
    have := Nat.prime_two.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_pow_self 2 hk0)).mp (hd.trans hk)); omega
  have ex3 : ¬ 3 ∣ p * m := fun hd => by
    have := Nat.prime_three.dvd_of_dvd_pow ((Nat.dvd_add_right (dvd_pow_self 3 hk0)).mp (hd.trans hk)); omega
  have hpo := hpp.odd_of_ne_two fun e => ex2 (e ▸ dvd_mul_right p m)
  show m ∣ 3 ^ m + 2 ^ m
  rw [← Nat.factorization_prime_le_iff_dvd hm0 (by positivity)]
  intro q hq
  by_cases hqm : q ∣ m
  swap
  · simp [Nat.factorization_eq_zero_of_not_dvd hqm]
  haveI : Fact q.Prime := ⟨hq⟩
  have hqk : q ∣ p * m := hqm.mul_left p
  have hqo := hq.odd_of_ne_two fun e => ex2 (e ▸ hqk)
  have hqp : q ≤ p := lrg q (Nat.mem_primeFactors.mpr ⟨hq, hqk, hk0⟩)
  have hi : q ∣ 3 ^ m + 2 ^ m := by
    have hkq := (ZMod.natCast_eq_zero_iff (3 ^ (p * m) + 2 ^ (p * m)) q).2 (hqk.trans hk)
    push_cast at hkq; rw [mul_comm p m, pow_mul, pow_mul] at hkq
    have pw : ((3 : ZMod q) ^ m) ^ p = (-((2 : ZMod q) ^ m)) ^ p := by rw [hpo.neg_pow]; exact eq_neg_of_add_eq_zero_left hkq
    have lo : (3 : ZMod q) ^ m = -((2 : ZMod q) ^ m) := by
      have cop : (Nat.card (ZMod q)ˣ).Coprime p := by
        rw [Nat.card_eq_fintype_card, ZMod.card_units, Nat.coprime_comm, hpp.coprime_iff_not_dvd]
        intro hd; have := hq.two_le; have := Nat.le_of_dvd (by omega : 0 < q - 1) hd; omega
      by_cases hx : (3 : ZMod q) ^ m = 0
      · rw [hx, zero_pow hpp.ne_zero] at pw; rw [hx, eq_comm]; exact (pow_eq_zero_iff hpp.ne_zero).mp pw.symm
      by_cases hy : -((2 : ZMod q) ^ m) = 0
      · rw [hy, zero_pow hpp.ne_zero] at pw; rw [hy]; exact (pow_eq_zero_iff hpp.ne_zero).mp pw
      exact congrArg Units.val (cop.pow_left_bijective.1 (Units.ext pw : Units.mk0 _ hx ^ p = Units.mk0 _ hy ^ p))
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; exact eq_neg_iff_add_eq_zero.mp lo
  have hx : ¬ q ∣ 3 ^ m := fun hd => ex3 (((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hd)) ▸ hqk)
  have bnd := (Nat.factorization_le_iff_dvd hk0 (by positivity)).mpr hk q
  rw [Nat.factorization_def _ hq, Nat.factorization_def _ hq, padicValNat.mul hpp.ne_zero hm0,
    mul_comm p m, pow_mul, pow_mul, padicValNat.pow_add_pow hqo hi hx hpo] at bnd
  rw [Nat.factorization_def _ hq, Nat.factorization_def _ hq]; omega
