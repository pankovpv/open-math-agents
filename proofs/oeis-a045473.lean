import OMAStatements.S_oeis_a045473
import Mathlib

open Polynomial UniqueFactorizationMonoid OMA.S_oeis_a045473

private lemma shift_cyclo (p : ℕ) [Fact p.Prime] :
    taylor (1 : ZMod p) (cyclotomic 7 (ZMod p)) = shiftedQuotient p := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [cyclotomic_prime]; simp [Finset.sum_range_succ, shiftedQuotient, C_ofNat, taylor_X] <;> ring

private lemma order_two {p : ℕ} (hc : p.Coprime 7) : orderOf (ZMod.unitOfCoprime p hc) = 2 ↔ p % 7 = 6 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [← orderOf_units, ZMod.coe_unitOfCoprime, CharP.orderOf_eq_two_iff 7 (by decide)]
  change (p : ZMod 7) = -1 ↔ _; rw [← (ZMod.val_injective 7).eq_iff, ZMod.val_natCast]; rfl

private lemma factor_degree {p : ℕ} [Fact p.Prime] (hc : p.Coprime 7)
    {f : (ZMod p)[X]} (hd : f ∣ cyclotomic 7 (ZMod p)) (hi : Irreducible f) :
    f.natDegree = orderOf (ZMod.unitOfCoprime p hc) := by
  simpa using natDegree_of_dvd_cyclotomic_of_irreducible (p := p) (f := 1) (by simp) hc hd hi

theorem OMA.solution : type_of% @OMA.S_oeis_a045473.main := by
  classical
  intro p hp; constructor
  · intro hmod
    have hc : p.Coprime 7 := (Nat.coprime_primes hp.out (by decide)).2 (by omega)
    let c := cyclotomic 7 (ZMod p)
    have hprod : (normalizedFactors c).prod = c :=
      (prod_normalizedFactors_eq (cyclotomic_ne_zero 7 (ZMod p))).trans (cyclotomic.monic 7 (ZMod p)).normalize_eq_self
    have hdeg (f) (hf : f ∈ normalizedFactors c) : f.natDegree = 2 :=
      (factor_degree hc (dvd_of_mem_normalizedFactors hf) (irreducible_of_normalized_factor _ hf)).trans ((order_two hc).2 hmod)
    have hcard : (normalizedFactors c).card = 3 := by
      have h := congrArg natDegree hprod
      rw [natDegree_multiset_prod _ (zero_notMem_normalizedFactors _), Multiset.map_congr rfl hdeg, Multiset.map_const',
        Multiset.sum_replicate, smul_eq_mul] at h
      change _ = (cyclotomic 7 (ZMod p)).natDegree at h; rw [natDegree_cyclotomic] at h
      have : Nat.totient 7 = 6 := by decide
      omega
    rcases Multiset.card_eq_three.mp hcard with ⟨f, g, h, hlist⟩
    have props (u) (hu : u ∈ normalizedFactors c) :
        (taylor (1 : ZMod p) u).Monic ∧ Irreducible (taylor (1 : ZMod p) u) ∧ (taylor (1 : ZMod p) u).natDegree = 2 :=
      ⟨by simpa [Monic, leadingCoeff_taylor] using (normalize_eq_self_iff_monic (irreducible_of_normalized_factor u hu).ne_zero).1 (normalize_normalized_factor u hu),
       (MulEquiv.irreducible_iff (taylorEquiv _)).2 (irreducible_of_normalized_factor u hu), (natDegree_taylor _ _).trans (hdeg u hu)⟩
    obtain ⟨fm, fi, fd⟩ := props f (by simp [hlist])
    obtain ⟨gm, gi, gd⟩ := props g (by simp [hlist])
    obtain ⟨hm, hi, hd⟩ := props h (by simp [hlist])
    refine ⟨_, _, _, fm, gm, hm, fi, gi, hi, fd, gd, hd, ?_⟩
    rw [← taylor_mul, ← taylor_mul, ← shift_cyclo]; exact congrArg _ (by simpa [hlist, mul_assoc] using hprod)
  · rintro ⟨f, g, h, _, _, _, fi, _, _, fd, _, _, heq⟩
    have dvdQ : f ∣ shiftedQuotient p := ⟨g * h, by simpa [mul_assoc] using heq.symm⟩
    by_cases h7 : p = 7
    · subst p
      have c7 : (7 : ZMod 7) = 0 := rfl
      have c21 : (21 : ZMod 7) = 0 := rfl
      have c35 : (35 : ZMod 7) = 0 := rfl
      rw [show shiftedQuotient 7 = X ^ 6 by simp [shiftedQuotient, c7, c21, c35]] at dvdQ
      have hle := natDegree_le_of_dvd (fi.prime.dvd_of_dvd_pow dvdQ) (X_ne_zero (R := ZMod 7))
      simp [fd] at hle
    · have hc := (Nat.coprime_primes hp.out (show Nat.Prime 7 by decide)).2 h7
      obtain ⟨u, hu⟩ := dvdQ
      have hu' := congrArg (taylor (-1 : ZMod p)) hu
      rw [← shift_cyclo, taylor_taylor, neg_add_cancel, taylor_zero, taylor_mul] at hu'
      have H := factor_degree hc ⟨_, hu'⟩ ((MulEquiv.irreducible_iff (taylorEquiv _)).2 fi)
      rw [natDegree_taylor, fd] at H; exact (order_two hc).1 H.symm
