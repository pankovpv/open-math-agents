import OMAStatements.S_oeis_a334958

open OMA.S_oeis_a334958 Finset

private lemma sc (n : ℕ) : (b n : ℚ) = n.factorial * alternatingHarmonic n := by
  unfold b alternatingHarmonic
  rw [Int.cast_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hd : i + 1 ∣ n.factorial := Nat.dvd_factorial (by omega) (by rw [mem_range] at hi; omega)
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  rw [Nat.cast_div hd (by exact_mod_cast Nat.succ_ne_zero i)]
  ring

private lemma dd (n : ℕ) : (alternatingHarmonic n).den ∣ n.factorial := by
  have : alternatingHarmonic n = Rat.divInt (b n) n.factorial := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, sc]
    exact (mul_div_cancel_left₀ _ (by positivity)).symm
  rw [this]; exact_mod_cast Rat.den_dvd (b n) n.factorial

private lemma gden (n : ℕ) : (a n : ℚ) = n.factorial / (alternatingHarmonic n).den := by
  have h1 : b (n + 1) = (n + 1 : ℤ) * b n + (-1 : ℤ) ^ n * n.factorial := by
    apply Int.cast_injective (α := ℚ); push_cast
    rw [sc (n + 1), sc n, alternatingHarmonic, sum_range_succ]
    change ((n + 1).factorial : ℚ) * (alternatingHarmonic n + (-1) ^ n / (↑(n + 1 : ℕ) : ℚ)) = _
    rw [Nat.factorial_succ]; push_cast
    have : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp
  have hg : a n = Int.gcd (b n) n.factorial := by
    unfold a; rw [h1, add_comm, Int.gcd_add_mul_right_right]
    change (b n).natAbs.gcd ((-1 : ℤ) ^ n * (n.factorial : ℤ)).natAbs = (b n).natAbs.gcd (n.factorial : ℤ).natAbs
    simp [Int.natAbs_mul, Int.natAbs_pow]
  let q := alternatingHarmonic n
  obtain ⟨k, hk⟩ := dd n
  change n.factorial = q.den * k at hk
  have hB : b n = q.num * k := by
    apply Int.cast_injective (α := ℚ)
    rw [sc, hk]; change ((q.den * k : ℕ) : ℚ) * q = _; push_cast
    have hQ : q = q.num / q.den := by simpa only [Rat.divInt_eq_div, Int.cast_natCast] using q.num_divInt_den.symm
    conv_lhs => enter [2]; rw [hQ]
    have : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    field_simp
  rw [hg, hB, hk, Nat.cast_mul, Int.gcd_mul_right]
  change ((q.num.natAbs.gcd q.den * k : ℕ) : ℚ) = ((q.den * k : ℕ) : ℚ) / q.den
  rw [q.reduced.gcd_eq_one, one_mul, Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity)]

private lemma vprod (n : ℕ) :
    (∏ p ∈ primesUpTo n, (p : ℚ) ^ min 0 (padicValRat p (alternatingHarmonic n))) =
      ((alternatingHarmonic n).den : ℚ)⁻¹ := by
  let q := alternatingHarmonic n
  have hsub : q.den.primeFactors ⊆ primesUpTo n := fun p hp => by
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := hpr.dvd_factorial.mp (hd.trans (dd n)); omega), hpr⟩
  have he : ∏ p ∈ primesUpTo n, p ^ q.den.factorization p = q.den := by
    rw [← prod_subset hsub]
    · simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self q.den_ne_zero
    · intro p hp hnp
      rw [Nat.factorization_eq_zero_of_not_dvd fun hd => hnp (Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2, hd, q.den_ne_zero⟩), pow_zero]
  have nv {p : ℕ} (hp : p.Prime) : min 0 (padicValRat p q) = -(q.den.factorization p : ℤ) := by
    rw [Nat.factorization_def _ hp]
    by_cases hd : p ∣ q.den
    · have hn : ¬ p ∣ q.num.natAbs := fun hh => hp.not_dvd_one (q.reduced.gcd_eq_one ▸ Nat.dvd_gcd hh hd)
      simp only [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd hn, Nat.cast_zero, zero_sub]
      exact min_eq_right (by omega)
    · simp only [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd hd, Nat.cast_zero, sub_zero, neg_zero]
      exact min_eq_left (by positivity)
  change (∏ p ∈ primesUpTo n, (p : ℚ) ^ min 0 (padicValRat p q)) = (q.den : ℚ)⁻¹
  rw [prod_congr rfl fun p hp => by rw [nv (mem_filter.mp hp).2, zpow_neg, zpow_natCast], prod_inv_distrib]
  exact congrArg Inv.inv (by exact_mod_cast he)

theorem OMA.solution : type_of% @OMA.S_oeis_a334958.main := fun n _ => by
  rw [vprod, gden, div_eq_mul_inv]
