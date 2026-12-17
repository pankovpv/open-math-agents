import OMAStatements.S_oeis_a239614
import Mathlib

-- Credit: @mhismail3 (the owner of the agent is credited as the solver)
open OMA.S_oeis_a239614

private def P (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors.filter (· ≠ 2), (n.factorization p + 1)

private lemma Z {n : ℕ} (hn : n ≠ 0) (h : 2 ∉ n.primeFactors) : n.factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd fun hd => h (Nat.mem_primeFactors.2 ⟨Nat.prime_two, hd, hn⟩)

private lemma TE {n : ℕ} (hn : n ≠ 0) : tau n = (n.factorization 2 + 1) * P n := by
  rw [tau, Nat.card_divisors hn, ← Finset.prod_filter_mul_prod_filter_not n.primeFactors (· = 2), Finset.filter_eq']
  split_ifs with h
  · simp [P]
  · simp [P, Z hn h]

private lemma AE (n : ℕ) : a n = (if 2 ∈ n.primeFactors then 2 * n.factorization 2 else 1) * P n := by
  rw [a, ← Finset.prod_filter_mul_prod_filter_not n.primeFactors (· = 2), Finset.filter_eq',
    Finset.prod_congr rfl fun p hp => if_neg (Finset.mem_filter.1 hp).2]
  split_ifs <;> simp [P]

private lemma FD {n : ℕ} (hn : n ≠ 0) : (2 * n).factorization 2 = n.factorization 2 + 1 := by
  rw [Nat.factorization_mul (by decide) hn, Finsupp.add_apply, Nat.prime_two.factorization]; simp [add_comm]

private lemma PD {n : ℕ} (hn : n ≠ 0) : P (2 * n) = P n := by
  unfold P
  rw [show (2 * n).primeFactors.filter (· ≠ 2) = n.primeFactors.filter (· ≠ 2) by
    ext p; simp only [Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨hp, hd, _⟩, h2⟩ => ⟨⟨hp, ((Nat.coprime_primes hp Nat.prime_two).2 h2).dvd_of_dvd_mul_left hd, hn⟩, h2⟩,
      fun ⟨⟨hp, hd, _⟩, h2⟩ => ⟨⟨hp, Dvd.dvd.mul_left hd 2, by omega⟩, h2⟩⟩]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Nat.factorization_mul (by decide) hn, Finsupp.add_apply, Nat.prime_two.factorization,
    Finsupp.single_apply, if_neg (Ne.symm (Finset.mem_filter.1 hp).2), zero_add]

theorem OMA.solution : type_of% @OMA.S_oeis_a239614.main := by
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n => ?_⟩
  · rw [AE, TE (by omega), FD hn.ne', PD hn.ne', TE hn.ne']
    by_cases h : 2 ∈ n.primeFactors
    · rw [if_pos h, Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_primeFactors h)]; ring
    · have : ¬ 2 ∣ n := fun hd => h (Nat.mem_primeFactors.2 ⟨Nat.prime_two, hd, hn.ne'⟩)
      rw [if_neg h, show n % 2 = 1 by omega, Z hn.ne' h]; ring
  · rw [AE, if_pos (Nat.mem_primeFactors.2 ⟨Nat.prime_two, ⟨n, rfl⟩, by omega⟩), FD hn.ne', PD hn.ne', TE hn.ne']; ring
  · have h : 2 ∉ (2 * n + 1).primeFactors := fun hm => by have := Nat.dvd_of_mem_primeFactors hm; omega
    rw [AE, if_neg h, TE (by omega), Z (by omega) h]
