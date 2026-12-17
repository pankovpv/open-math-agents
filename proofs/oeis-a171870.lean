import OMAStatements.S_oeis_a171870
import Mathlib

open OMA.S_oeis_a171870 Polynomial

private def op (m : ℕ) : ℕ := m / 2 ^ m.factorization 2

private lemma opo {m : ℕ} (h : ¬ 2 ∣ m) : op m = m := by
  simp [op, Nat.factorization_eq_zero_of_not_dvd h]

private lemma rc (t : ℕ) : ∀ m, 0 < m → (collatzStep^[t]) m = 1 → ∃ j, oddTerm (op m) j = 1 := by
  have sh : ∀ n j, oddTerm n (j + 1) = oddTerm (oddTerm n 1) j := fun n j => by
    induction j with | zero => rfl | succ j ih => simp only [oddTerm] at ih ⊢; rw [ih]
  have oph : ∀ {m}, 0 < m → 2 ∣ m → op (m / 2) = op m := fun {m} hm ⟨k, hk⟩ => by
    subst hk; have hk' : k ≠ 0 := by omega
    simp only [op, Nat.mul_div_cancel_left k two_pos]
    rw [Nat.factorization_mul two_ne_zero hk', Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, pow_add, pow_one, Nat.mul_div_mul_left _ _ two_pos]
  induction t with
  | zero => intro m _ h; subst h; exact ⟨0, by simp [op, oddTerm]⟩
  | succ t ih =>
    intro m hm h; rw [Function.iterate_succ_apply] at h
    by_cases h2 : 2 ∣ m
    · rw [show collatzStep m = m / 2 from if_pos h2] at h
      obtain ⟨j, hj⟩ := ih (m / 2) (by omega) h
      exact ⟨j, by rwa [oph hm h2] at hj⟩
    · rw [show collatzStep m = 3 * m + 1 from if_neg h2] at h
      obtain ⟨j, hj⟩ := ih _ (by omega) h
      exact ⟨j + 1, by rw [opo h2, sh]; exact hj⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a171870.main := fun hc n hn => by
  have hn2 : ¬ 2 ∣ n := by rintro ⟨k, rfl⟩; obtain ⟨r, hr⟩ := hn; omega
  obtain ⟨t, ht⟩ := hc n hn.pos
  obtain ⟨j, hj⟩ := rc t n hn.pos ht
  rw [opo hn2] at hj
  have h4 : Nat.factorization 4 2 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two]; simp
  have hex : ∃ p, 0 < p ∧ oddTerm n p = 1 := ⟨j + 1, by omega, by simp [oddTerm, hj, halvings, h4]⟩
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun k hk hkp h => Nat.find_min hex hkp ⟨hk, h⟩, ?_, ?_⟩
  · rw [trajectoryPolynomial]; congr 1
    generalize Nat.find hex = p
    induction p with
    | zero => simp [numerator]
    | succ p ih =>
      rw [numerator, ih, Finset.sum_range_succ, mul_add, Finset.mul_sum]
      have : ∀ j ∈ Finset.range p, X * (C ((2 : ℤ) ^ totalHalvings n j) * X ^ (p - 1 - j)) =
          C (2 ^ totalHalvings n j) * X ^ (p + 1 - 1 - j) := fun j hj => by
        rw [Finset.mem_range] at hj
        rw [show p + 1 - 1 - j = (p - 1 - j) + 1 by omega, pow_succ]; ring
      rw [Finset.sum_congr rfl this]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, pow_succ]; ring
  · have en : ∀ p, (numerator n p).eval 3 = 2 ^ totalHalvings n p * (oddTerm n p : ℤ) := fun p => by
      induction p with
      | zero => simp [numerator, totalHalvings, oddTerm]
      | succ p ih =>
        simp only [numerator, eval_add, eval_mul, eval_X, eval_C, ih, totalHalvings,
          Finset.sum_range_succ, pow_add, oddTerm]
        have h2 : ((3 * oddTerm n p + 1) / 2 ^ halvings (oddTerm n p) : ℕ) * (2 : ℤ) ^ halvings (oddTerm n p) =
            3 * oddTerm n p + 1 := by exact_mod_cast Nat.div_mul_cancel (Nat.ordProj_dvd _ _)
        linear_combination -(2 : ℤ) ^ (∑ i ∈ Finset.range p, halvings (oddTerm n i)) * h2
    rw [dvd_iff_isRoot, IsRoot, trajectoryPolynomial, eval_sub, en, eval_C, (Nat.find_spec hex).2]; simp
