import OMAStatements.S_oeis_a030433
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.Ring

-- Original proof: @anmolspace (#7813); translation and characteristic-five steps simplified.

open Polynomial UniqueFactorizationMonoid OMA.S_oeis_a030433

private lemma shift_eq (p : ℕ) [Fact p.Prime] :
    shiftedQuotient p = taylorEquiv (1 : ZMod p) (cyclotomic 5 (ZMod p)) := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hx : taylorEquiv (1 : ZMod p) X = X + 1 := by change taylor _ X = _; rw [taylor_X, map_one]
  simp only [shiftedQuotient, cyclotomic_prime, map_sum, map_pow, hx]

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a030433.main := by
  classical
  intro p hp
  by_cases he : p = 5
  · subst p
    have hc : cyclotomic 5 (ZMod 5) = (X - 1) ^ 4 := by
      simpa using cyclotomic_mul_prime_eq_pow_of_not_dvd (ZMod 5) (p := 5) (n := 1) (by decide)
    have hsh : shiftedQuotient 5 = (X : (ZMod 5)[X]) ^ 4 := by
      rw [shift_eq, hc, map_pow, map_sub, map_one]; change (taylor 1 X - 1) ^ 4 = _; simp [taylor_X]
    rw [quadraticFactors, hsh, (irreducible_X (R := ZMod 5)).normalizedFactors_pow, monic_X.normalize_eq_self]
    simp [Finset.filter_singleton, natDegree_X]
  have hc : p.Coprime 5 := hp.out.coprime_iff_not_dvd.mpr fun h =>
    he (((by decide : Nat.Prime 5).eq_one_or_self_of_dvd p h).resolve_left hp.out.ne_one)
  let e := taylorEquiv (1 : ZMod p)
  let q := cyclotomic 5 (ZMod p)
  have htn (f : (ZMod p)[X]) : normalize (e f) = e (normalize f) := by
    have hl : (e f).leadingCoeff = f.leadingCoeff := leadingCoeff_taylor 1 f
    simp only [normalize_apply, coe_normUnit, map_mul, hl, e, show taylorEquiv (1 : ZMod p) (C _) = C _ from taylor_C _ _]
  let E := normalizedFactorsEquiv (f := e) htn q
  have hsc : (quadraticFactors p).card = ((normalizedFactors q).toFinset.filter (fun f => f.natDegree = 2)).card := by
    rw [quadraticFactors, shift_eq]; symm
    refine Finset.card_equiv e.toEquiv fun f => ?_
    simp only [Finset.mem_filter, Multiset.mem_toFinset]
    exact ⟨fun ⟨hf, hd⟩ => ⟨(E ⟨f, hf⟩).2, (natDegree_taylor f _).trans hd⟩,
      fun ⟨hf, hd⟩ => ⟨by simpa [E, e] using (E.symm ⟨e f, hf⟩).2, (natDegree_taylor f _).symm.trans hd⟩⟩
  let u := ZMod.unitOfCoprime p hc
  let A := (normalizedFactors q).toFinset
  have deg (f : (ZMod p)[X]) (hf : f ∈ A) : f.natDegree = orderOf u := by
    simpa [u, q] using natDegree_of_mem_normalizedFactors_cyclotomic (p := p) (f := 1) (K := ZMod p) (by simp) hc (Multiset.mem_toFinset.mp hf)
  have card : A.card = 4 / orderOf u := by
    simpa [A, u, q, Nat.totient_prime (by decide : Nat.Prime 5)] using
      normalizedFactors_cyclotomic_card (K := ZMod p) (p := p) (f := 1) (by simp) hc
  have otwo : orderOf u = 2 ↔ p % 5 = 4 := by
    have table : ∀ v : (ZMod 5)ˣ, (v ^ 2 = 1 ∧ v ≠ 1) ↔ (v : ZMod 5) = 4 := by decide +kernel
    rw [orderOf_eq_prime_iff, table]; exact ZMod.natCast_eq_natCast_iff' p 4 5
  rw [hsc, show p % 10 = 9 ↔ p % 5 = 4 by rcases hp.out.eq_two_or_odd with h | h <;> omega, ← otwo]
  change orderOf u = 2 ↔ (A.filter (fun f => f.natDegree = 2)).card = 2
  by_cases h : orderOf u = 2
  · rw [Finset.filter_true_of_mem fun f hf => (deg f hf).trans h, card, h]
  · rw [Finset.filter_false_of_mem fun f hf hd => h ((deg f hf).symm.trans hd)]; simp [h]
