import OMAStatements.S_oeis_a008474

open OMA.S_oeis_a008474

theorem OMA.solution : type_of% @OMA.S_oeis_a008474.main := by
  have hpow {p k} (hp : p.Prime) (hk : k ≠ 0) : a (p ^ k) = p + k := by
    rw [a, Nat.primeFactors_prime_pow hk hp, Finset.sum_singleton, hp.factorization_pow]; simp
  have hpr {p} (hp : p.Prime) : a p = p + 1 := by simpa using hpow hp one_ne_zero
  have hmul {u v} (h : u.Coprime v) : a (u * v) = a u + a v := by
    have h0 {x y p : ℕ} (hc : x.Coprime y) (hp : p ∈ x.primeFactors) : y.factorization p = 0 := by
      obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.1 hp
      exact Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.1 (hc.coprime_dvd_left hd))
    rw [a, h.primeFactors_mul, Finset.sum_union h.disjoint_primeFactors, Nat.factorization_mul_of_coprime h]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun p hp => by simp [h0 h hp])
      (Finset.sum_congr rfl fun p hp => by simp [h0 h.symm hp])
  have hpb {p} (hp : 2 ≤ p) k : p + (k + 2) ≤ p ^ (k + 2) := by
    induction k with
    | zero => have := Nat.mul_le_mul_right p hp; rw [pow_two]; omega
    | succ k ih => have := Nat.mul_le_mul_left (p ^ (k + 2)) hp; rw [show k + 1 + 2 = k + 2 + 1 by omega, pow_succ]; omega
  have hbnd n : (2 ≤ n → 3 ≤ a n ∧ a n ≤ n + 1) ∧ (5 ≤ n → 5 ≤ a n) ∧ (12 ≤ n → ¬ n.Prime → a n + 2 ≤ n) := by
    induction n using Nat.recOnPosPrimePosCoprime with
    | zero => omega
    | one => omega
    | prime_pow p k hp hk =>
      have h2 := hp.two_le; rw [hpow hp hk.ne']
      refine ⟨fun _ => ⟨by omega, ?_⟩, fun hn => ?_, fun hn hnp => ?_⟩
      · by_cases h : k = 1; · simp [h]
        obtain ⟨e, rfl⟩ : ∃ e, k = e + 2 := ⟨k - 2, by omega⟩; have := hpb h2 e; omega
      · by_contra! h
        rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
        · simp at hn; omega
        · have : p = 2 := by omega
          simp [this] at hn
      · have hk1 : k ≠ 1 := fun h => hnp (by simpa [h] using hp)
        obtain ⟨e, rfl⟩ : ∃ e, k = e + 2 := ⟨k - 2, by omega⟩
        cases e with
        | zero =>
          have hp3 : 3 ≤ p := by
            by_contra! h
            have : p = 2 := by omega
            simp [this] at hn
          have := Nat.mul_le_mul_right p hp3; rw [pow_two]; omega
        | succ e =>
          have := hpb h2 e; have := Nat.mul_le_mul_left (p ^ (e + 2)) h2
          rw [show e + 1 + 2 = e + 2 + 1 by omega, pow_succ]; omega
    | coprime u v hu hv h ihu ihv =>
      obtain ⟨_, _⟩ := ihu.1 (by omega); obtain ⟨_, _⟩ := ihv.1 (by omega)
      have hs : 2 * u + 2 * v ≤ u * v + 4 := by nlinarith
      have h6 : 6 ≤ u * v := by
        have := Nat.mul_le_mul_left u (show 2 ≤ v by omega); have := Nat.mul_le_mul_right v (show 2 ≤ u by omega)
        by_contra! h'
        obtain rfl : u = 2 := by omega
        obtain rfl : v = 2 := by omega
        exact (by decide : ¬ Nat.Coprime 2 2) h
      rw [hmul h]; exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => by omega, fun _ _ => by omega⟩
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsm : n ≤ 12
    · have h6 : a 6 = 7 := by change a (2 * 3) = 7; rw [hmul (by decide), hpr Nat.prime_two, hpr Nat.prime_three]
      have h7 : a 7 = 8 := hpr (by decide)
      have h8 : a 8 = 5 := hpow (k := 3) Nat.prime_two (by decide)
      have h9 : a 9 = 5 := hpow (k := 2) Nat.prime_three (by decide)
      have h10 : a 10 = 9 := by change a (2 * 5) = 9; rw [hmul (by decide), hpr Nat.prime_two, hpr (by decide)]
      have h11 : a 11 = 12 := hpr (by decide)
      have h12 : a 12 = 8 := by change a (2 ^ 2 * 3) = 8; rw [hmul (by decide), hpow Nat.prime_two (by decide), hpr Nat.prime_three]
      interval_cases n
      · exact ⟨0, rfl⟩
      · exact ⟨3, by simp [h6, h7, h8]⟩
      · exact ⟨2, by simp [h7, h8]⟩
      · exact ⟨1, by simp [h8]⟩
      · exact ⟨1, by simp [h9]⟩
      · exact ⟨2, by simp [h10, h9]⟩
      · exact ⟨3, by simp [h11, h12, h8]⟩
      · exact ⟨2, by simp [h12, h8]⟩
    by_cases hp : n.Prime
    · have hnp : ¬ (n + 1).Prime := fun h => by
        have hd : 2 ∣ n + 1 := by rcases hp.eq_two_or_odd with h2 | hodd <;> omega
        have := h.eq_one_or_self_of_dvd 2 hd; omega
      have ⟨hl, hu⟩ := (hbnd (n + 1)).2
      obtain ⟨k, hk⟩ := ih (a (n + 1)) (by have := hu (by omega) hnp; omega) (hl (by omega))
      exact ⟨k + 2, by simpa only [Function.iterate_succ_apply, hpr hp] using hk⟩
    · have ⟨hl, hu⟩ := (hbnd n).2
      obtain ⟨k, hk⟩ := ih (a n) (by have := hu (by omega) hp; omega) (hl (by omega))
      exact ⟨k + 1, by simpa only [Function.iterate_succ_apply] using hk⟩
