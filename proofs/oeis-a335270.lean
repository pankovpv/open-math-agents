import OMAStatements.S_oeis_a335270

open OMA.S_oeis_a335270

private lemma dp {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).divisors = (a.divisors ×ˢ b.divisors).image fun x => x.1 * x.2 := by
  ext d; simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product]
  exact ⟨fun hd => let ⟨u, v, hu, hv, e⟩ := exists_dvd_and_dvd_of_dvd_mul hd.1; ⟨(u, v), ⟨⟨hu, ha⟩, ⟨hv, hb⟩⟩, e.symm⟩,
    fun ⟨⟨_, _⟩, ⟨⟨hu, _⟩, ⟨hv, _⟩⟩, e⟩ => ⟨e ▸ mul_dvd_mul hu hv, mul_ne_zero ha hb⟩⟩

private lemma pl : Nat.Prime 2518421 := by norm_num

private lemma fac : Nat.primeFactors 112731880267741 = {29, 7, 109, 17, 2518421} := by
  rw [show (112731880267741 : ℕ) = 29 * (7 ^ 2 * (109 * (17 ^ 2 * 2518421))) from rfl,
    Nat.primeFactors_mul, Nat.primeFactors_mul, Nat.primeFactors_mul, Nat.primeFactors_mul,
    Nat.primeFactors_prime_pow (by decide : (2 : ℕ) ≠ 0) (by norm_num : Nat.Prime 7),
    Nat.primeFactors_prime_pow (by decide : (2 : ℕ) ≠ 0) (by norm_num : Nat.Prime 17),
    (by norm_num : Nat.Prime 29).primeFactors, (by norm_num : Nat.Prime 109).primeFactors,
    pl.primeFactors] <;> try norm_num
  decide +kernel

private lemma pu : (unitaryDivisors 112731880267741).filter (· < 112731880267741) =
    {1, 29, 49, 109, 289, 1421, 3161, 5341, 8381, 14161, 31501, 154889, 410669, 913529, 1543549,
      2518421, 44762921, 73034209, 123402629, 274507889, 727823669, 3578676241, 7960728781,
      13450886561, 21106886401, 35663359781, 79332779921, 390075710269, 1034237433649,
      2300650617709, 3887306216129} := by
  have hd := congrArg Nat.divisors (show (112731880267741 : ℕ) = 29 * (7 ^ 2 * (109 * (17 ^ 2 * 2518421))) from rfl)
  rw [dp, dp, dp, dp, Nat.Prime.divisors (by norm_num : Nat.Prime 29),
    show (7 ^ 2 : ℕ).divisors = {1, 7, 49} by decide, Nat.Prime.divisors (by norm_num : Nat.Prime 109),
    show (17 ^ 2 : ℕ).divisors = {1, 17, 289} by decide, pl.divisors] at hd
  all_goals try norm_num
  unfold unitaryDivisors; rw [hd]; decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a335270.main) := fun h => by
  obtain ⟨n, hp, hm⟩ := h _ ⟨by rw [fac]; decide, 29, by unfold harmMean; rw [pu]; decide +kernel⟩
  have hn : 1 < n := by
    by_contra! hn; interval_cases n
    · simp at hm
    · exact Nat.not_prime_zero (by simpa [show usigma 1 = 1 by decide] using hp)
  have hnp : n ≤ usigma n - 1 := by
    have hn0 : n ≠ 0 := by omega
    have hs : ({1, n} : Finset ℕ) ⊆ unitaryDivisors n := by
      simp [Finset.insert_subset_iff, unitaryDivisors, Nat.mem_divisors, hn0, Nat.div_self (Nat.pos_of_ne_zero hn0)]
    have h := Finset.sum_le_sum_of_subset hs (f := id)
    simp [Finset.sum_insert, ne_of_lt hn, usigma] at h ⊢; omega
  have hmem : usigma n - 1 ∈ Nat.primeFactors 112731880267741 :=
    Nat.mem_primeFactors.mpr ⟨hp, hm ▸ dvd_mul_left _ _, by decide⟩
  rw [fac] at hmem
  have hb : usigma n - 1 ≤ 2518421 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h <;> rw [h] <;> decide
  have := Nat.mul_le_mul (hnp.trans hb) hb; omega
