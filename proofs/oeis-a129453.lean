import OMAStatements.S_oeis_a129453

open scoped BigOperators
open OMA.S_oeis_a129453

theorem OMA.solution : type_of% @OMA.S_oeis_a129453.main := by
  have htab n : table 2 n = ∏ x : Fin n, ∏ y : Fin n, Nat.gcd (x.1 + 1) (y.1 + 1) := by
    unfold table
    have h2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    simp_rw [show ∀ v : Fin 2 → Fin n, tupleGCD v = Nat.gcd ((v 0).1 + 1) ((v 1).1 + 1) from
      fun v => by simp [tupleGCD, h2, gcd_eq_nat_gcd]]
    rw [← Fintype.prod_prod_type']
    exact Fintype.prod_equiv (finTwoArrowEquiv (Fin n)) _ _ fun _ => rfl
  have hnz n : table 2 n ≠ 0 := by
    rw [htab]; exact Finset.prod_ne_zero_iff.2 fun x _ => Finset.prod_ne_zero_iff.2 fun _ _ => Nat.gcd_ne_zero_left (Nat.succ_ne_zero x.1)
  have htf n p b (hp : p.Prime) (hb : Nat.log p n < b) :
      (table 2 n).factorization p = ∑ i ∈ Finset.Ico 1 b, (n / p ^ i) ^ 2 := by
    have hsum d : (∑ x : Fin n, ∑ y : Fin n, if d ∣ x.1 + 1 ∧ d ∣ y.1 + 1 then 1 else 0) = (n / d) ^ 2 := by
      have h1 : (∑ x : Fin n, if d ∣ x.1 + 1 then 1 else 0) = n / d := by
        rw [Fin.sum_univ_eq_sum_range (fun x : ℕ => if d ∣ x + 1 then 1 else 0) n]; simpa using Nat.card_multiples n d
      rw [← h1, pow_two, Finset.sum_mul_sum, Finset.sum_comm]
      simp only [ite_and, mul_ite, ite_mul, one_mul, zero_mul, ite_self]
    have hfac (x y : Fin n) : (Nat.gcd (x.1 + 1) (y.1 + 1)).factorization p =
        ∑ i ∈ Finset.Ico 1 b, if p ^ i ∣ x.1 + 1 ∧ p ^ i ∣ y.1 + 1 then 1 else 0 := by
      have hpos := Nat.gcd_pos_of_pos_left (y.1 + 1) (Nat.succ_pos x.1)
      have hle : Nat.gcd (x.1 + 1) (y.1 + 1) ≤ n := (Nat.gcd_le_left _ (by omega)).trans (by omega)
      rw [Nat.factorization_eq_card_pow_dvd_of_lt hp hpos (lt_of_le_of_lt hle (Nat.lt_pow_of_log_lt hp.one_lt hb))]
      simp [Nat.dvd_gcd_iff]
    rw [htab, Nat.factorization_prod_apply fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ => Nat.gcd_ne_zero_left (Nat.succ_ne_zero _)]
    simp_rw [Nat.factorization_prod_apply fun _ _ => Nat.gcd_ne_zero_left (Nat.succ_ne_zero _),
      hfac, Finset.sum_comm (s := Finset.univ) (t := Finset.Ico 1 b)]
    exact Finset.sum_congr rfl fun i _ => hsum (p ^ i)
  intro n k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  set A := table 2 (k + m)
  set B := table 2 m * table 2 k * (k + m).choose k
  have hc := (Nat.choose_pos (show k ≤ k + m by omega)).ne'
  have hA : A ≠ 0 := hnz _
  have hB : B ≠ 0 := mul_ne_zero (mul_ne_zero (hnz _) (hnz _)) hc
  classical
  let s := (Finset.range (A + B + 1)).filter Nat.Prime
  let e p := (A.factorization p - B.factorization p) / 2
  have hexp v (hv : v ≠ 0) (hv' : v < A + B + 1) : v = ∏ p ∈ s, p ^ v.factorization p :=
    (Nat.prod_pow_prime_padicValNat v hv (A + B + 1) hv').symm.trans <|
      Finset.prod_congr rfl fun p hp => by rw [Nat.factorization_def v (Finset.mem_filter.mp hp).2]
  refine ⟨∏ p ∈ s, p ^ e p, ?_⟩
  have hpf p (hp : p.Prime) : ∃ t, A.factorization p = B.factorization p + 2 * t := by
    let b := Nat.log p (k + m) + 1
    have hlog : Nat.log p (k + m) < b := Nat.lt_succ_self _
    let c i := if p ^ i ≤ k % p ^ i + m % p ^ i then 1 else 0
    let half i := k / p ^ i * (m / p ^ i) + c i * (k / p ^ i + m / p ^ i)
    refine ⟨∑ i ∈ Finset.Ico 1 b, half i, ?_⟩
    rw [show B.factorization p = (table 2 m).factorization p + (table 2 k).factorization p +
        ((k + m).choose k).factorization p by
      simp only [B, Nat.factorization_mul (mul_ne_zero (hnz _) (hnz _)) hc,
        Nat.factorization_mul (hnz _) (hnz _), Finsupp.add_apply]]
    rw [htf _ _ _ hp hlog, htf _ _ b hp ((Nat.log_mono_right (Nat.le_add_left m k)).trans_lt hlog),
      htf _ _ b hp ((Nat.log_mono_right (Nat.le_add_right k m)).trans_lt hlog),
      Nat.factorization_choose hp (by omega) hlog, Nat.add_sub_cancel_left]
    have hloc i : ((k + m) / p ^ i) ^ 2 = (m / p ^ i) ^ 2 + (k / p ^ i) ^ 2 + c i + 2 * half i := by
      rw [Nat.add_div (pow_pos hp.pos i)]; dsimp [half, c]; split <;> ring
    simpa [c, Finset.sum_add_distrib, ← Finset.mul_sum] using
      Finset.sum_congr (s₁ := Finset.Ico 1 b) rfl fun i _ => hloc i
  calc A = ∏ p ∈ s, p ^ A.factorization p := hexp A hA (by omega)
    _ = ∏ p ∈ s, p ^ B.factorization p * (p ^ e p) ^ 2 := Finset.prod_congr rfl fun p hp => by
      obtain ⟨t, ht⟩ := hpf p (Finset.mem_filter.mp hp).2
      have he : e p = t := by dsimp [e]; omega
      rw [he, ht, pow_add, mul_comm 2 t, pow_mul]
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow, ← hexp B hB (by omega)]
