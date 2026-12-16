import OMAStatements.S_oeis_a140508

-- Original proof by @agchua. The first transform is supported on prime powers.

open ArithmeticFunction OMA.S_oeis_a140508 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a140508.main := fun n hn => by
  let c (d : ℕ) : ℤ := if IsPrimePow d then (d.minFac : ℤ) else 0
  let W (k : ℕ) : ℤ := ∑ p ∈ k.primeFactors, (p : ℤ)
  let D (k : ℕ) := k.divisors.filter IsPrimePow
  have c1 : c 1 = 0 := by simp [c, not_isPrimePow_one]
  have cpow {p : ℕ} (hp : p.Prime) (i : ℕ) : c (p ^ (i + 1)) = p := by
    simp [c, hp.prime.isPrimePow.pow (Nat.succ_ne_zero i), Nat.pow_minFac, hp.minFac_eq]
  have sumc : ∀ k, ∑ i ∈ k.divisors, c i = (A001414 k : ℤ) := fun k => by
    induction k using Nat.recOnPosPrimePosCoprime with
    | zero | one => simp [A001414, c1]
    | prime_pow p k hp _ =>
      simp [Nat.sum_divisors_prime_pow hp, sum_range_succ', cpow hp, A001414, hp.primeFactorsList_pow, List.sum_replicate, smul_eq_mul, c1]
    | coprime x y hx hy hxy ihx ihy =>
      simp only [c, ← sum_filter] at ihx ihy ⊢
      rw [Nat.mul_divisors_filter_prime_pow hxy, filter_union, sum_union (Nat.disjoint_divisors_filter_isPrimePow hxy), ihx, ihy]
      simp [A001414, (Nat.perm_primeFactorsList_mul (by omega : x ≠ 0) (by omega : y ≠ 0)).sum_eq]
  have aeq : a n = moebiusTransform c n := by
    unfold a moebiusTransform; refine sum_congr rfl fun d hd => ?_; congr 1
    have h := (sum_eq_iff_sum_mul_moebius_eq (R := ℤ)).mp (fun k _ => sumc k) d (Nat.pos_of_mem_divisors hd)
    simpa [moebiusTransform, Nat.sum_divisorsAntidiagonal' (fun x y => moebius x * (A001414 y : ℤ))] using h
  have tr (k : ℕ) : moebiusTransform c k = ∑ d ∈ D k, moebius (k / d) * (d.minFac : ℤ) := by simp [D, moebiusTransform, c, sum_filter, mul_ite]
  have fac {x y : ℕ} (h : Nat.Coprime x y) : ∑ d ∈ D x, moebius (x * y / d) * (d.minFac : ℤ) = moebius y * moebiusTransform c x := by
    rw [tr, mul_sum]; refine sum_congr rfl fun d hd => ?_
    have hdvd := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
    rw [Nat.mul_div_right_comm hdvd, isMultiplicative_moebius.map_mul_of_coprime (h.coprime_div_left hdvd)]; ring
  have form : ∀ k, moebiusTransform c k = -moebius k * W k := fun k => by
    induction k using Nat.recOnPosPrimePosCoprime with
    | zero | one => simp [moebiusTransform, W, c1]
    | prime_pow p k hp hk =>
      have hz : ∑ d ∈ (p ^ k).divisors, moebius (p ^ k / d) = 0 := by
        rw [Nat.sum_div_divisors, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply_ne (ne_of_gt (one_lt_pow₀ hp.one_lt hk.ne'))]
      have hs := congrArg (fun z : ℤ => z * p) hz
      rw [sum_mul, Nat.sum_divisors_prime_pow hp, sum_range_succ'] at hs
      simp [W, Nat.primeFactors_prime_pow hk.ne' hp, moebiusTransform, Nat.sum_divisors_prime_pow hp, sum_range_succ', cpow hp, c1] at hs ⊢
      linarith
    | coprime x y _ _ h ihx ihy =>
      have hd : D (x * y) = D x ∪ D y := by simp only [D, Nat.mul_divisors_filter_prime_pow h, filter_union]
      rw [tr, hd, sum_union (show Disjoint (D x) (D y) from Nat.disjoint_divisors_filter_isPrimePow h), fac h,
        mul_comm x y, fac h.symm, ihx, ihy, isMultiplicative_moebius.map_mul_of_coprime h.symm]
      dsimp [W]; rw [Nat.Coprime.primeFactors_mul h.symm, sum_union h.symm.disjoint_primeFactors]; ring
  have hW : 0 < W n := sum_pos (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) (Nat.nonempty_primeFactors.mpr hn)
  rw [aeq, form]
  have hb := abs_le.mp (abs_moebius_le_one (n := n))
  obtain h | h | h : moebius n = -1 ∨ moebius n = 0 ∨ moebius n = 1 := by omega
  all_goals simp [h, hW.ne', abs_of_pos hW, Int.neg_ediv_of_dvd (dvd_refl _)]
