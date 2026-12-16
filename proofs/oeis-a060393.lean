import OMAStatements.S_oeis_a060393

open OMA.S_oeis_a060393

private lemma avoid (q : ℕ) (hq : q.Prime) : ∃ r : ℕ, ∀ k : ℕ, ¬ q ∣ k ^ 2 + k + r := by
  have := Fact.mk hq
  have hns : ¬ Function.Surjective (fun x : ZMod q => x ^ 2 + x) := by
    rw [← Finite.injective_iff_surjective]
    intro h
    have : (1 : ZMod q) = 0 := by linear_combination h (show (0 : ZMod q) ^ 2 + 0 = (-1) ^ 2 + (-1) by simp)
    exact one_ne_zero this
  simp only [Function.Surjective, not_forall, not_exists] at hns
  obtain ⟨s, hs⟩ := hns
  refine ⟨(-s).val, fun k hk => ?_⟩
  have h0 : ((k ^ 2 + k + (-s).val : ℕ) : ZMod q) = 0 := (CharP.cast_eq_zero_iff (ZMod q) q _).mpr hk
  push_cast at h0; rw [ZMod.natCast_zmod_val] at h0
  exact hs k (by linear_combination h0)

private lemma ex_m (p : ℕ) (hp : p.Prime) :
    ∀ N, ∃ m, p ∣ m ∧ ∀ q, q.Prime → q < N → q < p → ∀ k, ¬ q ∣ k ^ 2 + k + m
  | 0 => ⟨0, dvd_zero p, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | N + 1 => by
    obtain ⟨m, hpm, hm⟩ := ex_m p hp N
    by_cases hN : N.Prime ∧ N < p
    · obtain ⟨r, hr⟩ := avoid N hN.1
      have hcop : Nat.Coprime (p * (N - 1).factorial) N := Nat.Coprime.mul_left
        (by rw [Nat.coprime_comm, hN.1.coprime_iff_not_dvd]; intro h; rcases (Nat.dvd_prime hp).mp h with h1 | h1; exact hN.1.one_lt.ne' h1; omega)
        (by rw [Nat.coprime_comm, hN.1.coprime_iff_not_dvd, hN.1.dvd_factorial]; have := hN.1.one_lt; omega)
      obtain ⟨m', h1, h2⟩ := Nat.chineseRemainder hcop m r
      refine ⟨m', (Nat.ModEq.dvd_iff (Nat.ModEq.of_mul_right _ h1) dvd_rfl).mpr hpm, fun q hq hqN hqp k hd => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hqN with hlt | rfl
      · exact hm q hq hlt hqp k ((Nat.ModEq.dvd_iff (Nat.ModEq.add_left _ ((Nat.ModEq.of_mul_left _ h1).of_dvd (Nat.dvd_factorial hq.pos (by omega)))) dvd_rfl).mp hd)
      · exact hr k ((Nat.ModEq.dvd_iff (Nat.ModEq.add_left _ h2) dvd_rfl).mp hd)
    · exact ⟨m, hpm, fun q hq hqN hqp k => (Nat.lt_succ_iff_lt_or_eq.mp hqN).elim (fun hlt => hm q hq hlt hqp k) (fun h => absurd ⟨h ▸ hq, h ▸ hqp⟩ hN)⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a060393.main := by
  intro n _ p
  have hp : p.Prime := Nat.prime_nth_prime (n - 1)
  have hex : ∃ m, 2 ≤ m ∧ IsSmallestEulerTrinomialPrime m p := by
    obtain ⟨m, hpm, hm⟩ := ex_m p hp p
    refine ⟨m + p * (p - 1).factorial * 2, by have := hp.two_le; have := Nat.factorial_pos (p - 1); nlinarith, hp, ⟨0, ?_, ?_⟩⟩
    · simpa using dvd_add hpm (dvd_mul_of_dvd_left (dvd_mul_right p _) 2)
    · intro q hq ⟨j, hj⟩; by_contra hlt; push Not at hlt
      have hq1 : q ∣ p * (p - 1).factorial * 2 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_factorial hq.pos (by omega)) p) 2
      rw [show j ^ 2 + j + (m + p * (p - 1).factorial * 2) = j ^ 2 + j + m + p * (p - 1).factorial * 2 by ring] at hj
      exact hm q hq hlt hlt j ((Nat.dvd_add_left hq1).mp hj)
  classical
  let m := Nat.find hex
  have hm := Nat.find_spec hex
  have hmin : ∀ m' < m, ¬ (2 ≤ m' ∧ IsSmallestEulerTrinomialPrime m' p) := fun _ h => Nat.find_min hex h
  have hk : ∃ k, p ∣ k ^ 2 + k + m := let ⟨k0, hk0, _⟩ := hm.2.2; ⟨k0, hk0⟩
  let k := Nat.find hk
  have hk1 := Nat.find_spec hk
  have hkmin : ∀ j < k, ¬ p ∣ j ^ 2 + j + m := fun _ h => Nat.find_min hk h
  refine ⟨k, ⟨m, hm.1, hm.2, fun m' h2 hlt hS => hmin m' hlt ⟨h2, hS⟩, hk1, hkmin⟩, ?_⟩
  rintro k' ⟨m', h2', hS', hmin', hd', hlow'⟩
  have hmm : m' = m := le_antisymm (not_lt.mp fun h => hmin' m hm.1 h hm.2) (not_lt.mp fun h => hmin m' h ⟨h2', hS'⟩)
  rw [hmm] at hd' hlow'
  exact le_antisymm (not_lt.mp fun h => hlow' k h hk1) (not_lt.mp fun h => hkmin k' h hd')
