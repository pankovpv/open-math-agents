import OMAStatements.S_oeis_a062368
open OMA.S_oeis_a062368 ArithmeticFunction

-- Proof of R. J. Mathar's conjecture for OEIS A062368.
private def F : ArithmeticFunction ℕ := ⟨fun n => if n = 0 then 0 else fourPowOmega n, by simp⟩

private lemma Fm : F.IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [F, fourPowOmega], fun hm hn h => ?_⟩
  simp only [F, coe_mk, if_neg (mul_ne_zero hm hn), if_neg hm, if_neg hn, fourPowOmega]
  rw [Nat.Coprime.primeFactors_mul h, Finset.card_union_of_disjoint h.disjoint_primeFactors, pow_add]

private lemma c1 (n : ℕ) : invMobius fourPowOmega n = (zeta * F) n := by
  rw [zeta_mul_apply]; exact Finset.sum_congr rfl fun d hd => by
    simp [F, (Nat.pos_of_mem_divisors hd).ne']

private lemma c2 (n : ℕ) : invMobius (invMobius fourPowOmega) n = (zeta * (zeta * F)) n := by
  rw [zeta_mul_apply]; exact Finset.sum_congr rfl fun d _ => c1 d

private lemma c3 (n : ℕ) : invMobius (invMobius (invMobius fourPowOmega)) n = (zeta * (zeta * (zeta * F))) n := by
  rw [zeta_mul_apply]; exact Finset.sum_congr rfl fun d _ => c2 d

private lemma Fp {p l : ℕ} (hp : p.Prime) : F (p ^ l) = if l = 0 then 1 else 4 := by
  simp only [F, coe_mk, if_neg (pow_ne_zero _ hp.ne_zero), fourPowOmega]
  rcases l.eq_zero_or_pos with rfl | hl
  · simp
  · rw [if_neg hl.ne', Nat.primeFactors_prime_pow hl.ne' hp, Finset.card_singleton, pow_one]

private lemma S1 {p : ℕ} (hp : p.Prime) (k : ℕ) : (zeta * F) (p ^ k) = 1 + 4 * k := by
  rw [zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  induction k with
  | zero => simp [Fp hp]
  | succ k ih => rw [Finset.sum_range_succ, ih, Fp hp, if_neg (by omega)]; ring

private lemma S2 {p : ℕ} (hp : p.Prime) (k : ℕ) : (zeta * (zeta * F)) (p ^ k) = (k + 1) * (2 * k + 1) := by
  rw [zeta_mul_apply, Nat.sum_divisors_prime_pow hp, Finset.sum_congr rfl fun x _ => S1 hp x]
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

private lemma S3 {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (zeta * (zeta * (zeta * F))) (p ^ k) * 6 = (k + 1) * (k + 2) * (4 * k + 3) := by
  rw [zeta_mul_apply, Nat.sum_divisors_prime_pow hp, Finset.sum_congr rfl fun x _ => S2 hp x]
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a062368.main := fun n hn => by
  rw [c3, (isMultiplicative_zeta.mul (isMultiplicative_zeta.mul (isMultiplicative_zeta.mul Fm))).multiplicative_factorization _ hn.ne']
  exact Finsupp.prod_congr fun p hp => Nat.div_eq_of_eq_mul_left (by decide)
    (S3 (Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)) _).symm
