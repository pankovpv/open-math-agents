import OMAStatements.S_oeis_a328308

-- Problem: A328308: a(n) = 1 if k-th arithmetic derivative of n is zero for some k, otherwise 0.
-- Upstream: formal-conjectures statements/oeis-a328308.lean:0 (declaration OMA.S_oeis_a328308.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: for n > 0 the iterates of D starting at n reach 0 exactly when those starting at D(n)
-- do, so a(n) = a(D(n)), which is the claim when every exponent satisfies e < p. If p^e || n with
-- e >= p, then p^p | n; for x > 0 with p^p | x, every term e_q * x/q of D(x) is a multiple of p^p
-- (for q = p use e_p = p, where the term is x, or e_p > p, where p^p | x/p; for q <> p use
-- coprimality), and the p-term is positive. So all iterates are positive and a(n) = 0.

open OMA.S_oeis_a328308 in
theorem OMA.solution : type_of% @OMA.S_oeis_a328308.main := by
  refine ⟨by rw [a, if_pos ⟨0, rfl⟩], fun n hn => ?_⟩
  by_cases hall : ∀ p ∈ n.primeFactors, n.factorization p < p
  · have hA : A359550 n = 1 := by
      rw [A359550, if_neg hn.ne']
      exact Finset.prod_eq_one fun p hp => if_pos (hall p hp)
    have hiff : (∃ k, D^[k] n = 0) ↔ ∃ k, D^[k] (D n) = 0 :=
      ⟨fun ⟨k, hk⟩ => by cases k with
          | zero => exact absurd hk hn.ne'
          | succ k => exact ⟨k, (Function.iterate_succ_apply D k n).symm.trans hk⟩,
       fun ⟨k, hk⟩ => ⟨k + 1, (Function.iterate_succ_apply D k n).trans hk⟩⟩
    rw [hA, one_mul, a, a]
    by_cases h : ∃ k, D^[k] n = 0
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (h ∘ hiff.mpr)]
  · push Not at hall
    obtain ⟨p, hp, hle⟩ := hall
    obtain ⟨hp', _, _⟩ := Nat.mem_primeFactors.mp hp
    have hpx : p ^ p ∣ n := (hp'.pow_dvd_iff_le_factorization hn.ne').mpr hle
    have hA : A359550 n = 0 := by
      rw [A359550, if_neg hn.ne']
      exact Finset.prod_eq_zero hp (if_neg (by omega))
    have hit : ∀ k x, x ≠ 0 → p ^ p ∣ x → D^[k] x ≠ 0 ∧ p ^ p ∣ D^[k] x := by
      intro k
      induction k with
      | zero => exact fun _ hx h => ⟨hx, h⟩
      | succ k ih =>
        intro x hx h
        rw [Function.iterate_succ_apply]
        refine ih (D x) ?_ ?_
        · have hd : p ∣ x := (dvd_pow_self p hp'.ne_zero).trans h
          have hm := Nat.mem_primeFactors.mpr ⟨hp', hd, hx⟩
          have h1 := Nat.mul_pos (hp'.factorization_pos_of_dvd hx hd)
            (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hd) hp'.pos)
          have h2 : x.factorization p * (x / p) ≤ D x :=
            Finset.single_le_sum (f := fun q => x.factorization q * (x / q))
              (fun _ _ => Nat.zero_le _) hm
          omega
        · refine Finset.dvd_sum fun q hq => ?_
          obtain ⟨hqp, hqx, _⟩ := Nat.mem_primeFactors.mp hq
          by_cases hpq : q = p
          · subst hpq
            rcases Nat.eq_or_lt_of_le ((hp'.pow_dvd_iff_le_factorization hx).mp h) with h1 | h2
            · rwa [← h1, Nat.mul_div_cancel' hqx]
            · exact dvd_mul_of_dvd_right (Nat.dvd_div_of_mul_dvd (by
                rw [← pow_succ']
                exact (hp'.pow_dvd_iff_le_factorization hx).mpr h2)) _
          · exact dvd_mul_of_dvd_right ((((Nat.coprime_primes hp' hqp).mpr (Ne.symm hpq)).pow_left p).dvd_of_dvd_mul_left
              (by rwa [Nat.mul_div_cancel' hqx])) _
    rw [hA, zero_mul, a, if_neg fun ⟨k, hk⟩ => (hit k n hn.ne' hpx).1 hk]
