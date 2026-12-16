import OMAStatements.S_oeis_a106639
import Mathlib

open ArithmeticFunction OMA.S_oeis_a106639

theorem OMA.solution : type_of% @OMA.S_oeis_a106639.main := by
  intro p
  constructor
  · rintro ⟨⟨hp, -⟩, h⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hp2 := hp.two_le
    by_cases hs : p = 2 ∨ p = 3; · omega
    push_neg at hs
    have h2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hs.1
    have h3 : p % 3 ≠ 0 := fun h0 => hs.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    have h24 : 24 ∣ (p - 1) * (p + 1) := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.mul_mod, show (p - 1) % 24 = (p % 24 + 23) % 24 by omega, show (p + 1) % 24 = (p % 24 + 1) % 24 by omega]
      have hr := Nat.mod_lt p (by norm_num : 0 < 24)
      have a2 : p % 24 % 2 = 1 := by omega
      have a3 : p % 24 % 3 ≠ 0 := by omega
      generalize p % 24 = r at hr a2 a3; interval_cases r <;> simp_all
    obtain ⟨m, hm⟩ := h24
    have hm0 : m ≠ 0 := fun h0 => by have := Nat.mul_ne_zero (show p - 1 ≠ 0 by omega) (show p + 1 ≠ 0 by omega); omega
    have hΩ : cardFactors ((p - 1) * p * (p + 1)) = 5 + cardFactors m := by
      rw [show (p - 1) * p * (p + 1) = ((p - 1) * (p + 1)) * p by ring, hm,
        cardFactors_mul (Nat.mul_ne_zero (by norm_num) hm0) hp.ne_zero, cardFactors_mul (by norm_num) hm0,
        show (24 : ℕ) = 2 ^ 3 * 3 by norm_num, cardFactors_mul (by norm_num) (by norm_num),
        cardFactors_apply_prime_pow Nat.prime_two, cardFactors_apply_prime Nat.prime_three, cardFactors_apply_prime hp]; ring
    rw [hΩ] at h
    rcases Nat.lt_or_ge (cardFactors m) 1 with h0 | h1
    · obtain rfl : m = 1 := (cardFactors_eq_zero_iff_eq_zero_or_one.mp (by omega)).resolve_left hm0
      by_contra hc; have := Nat.mul_le_mul (show 5 ≤ p - 1 by omega) (show 7 ≤ p + 1 by omega); omega
    · have hq : m.Prime := cardFactors_eq_one_iff_prime.mp (by omega)
      have n23 : p ≠ 23 := by rintro rfl; rw [show m = 22 by omega] at hq; norm_num at hq
      have n25 : p ≠ 25 := by rintro rfl; rw [show m = 26 by omega] at hq; norm_num at hq
      have hdiv : Nat.divisors 24 = {1, 2, 3, 4, 6, 8, 12, 24} := by decide
      rcases hq.dvd_mul.mp ⟨24, by rw [hm]; ring⟩ with ⟨s, hs⟩ | ⟨s, hs⟩
      · have hd : p + 1 ∣ 24 := ⟨s, by have := Nat.eq_of_mul_eq_mul_left hq.pos (show m * (s * (p + 1)) = m * 24 by rw [← mul_assoc, ← hs, hm]; ring); linarith⟩
        have hm' := Nat.mem_divisors.mpr ⟨hd, by norm_num⟩; rw [hdiv] at hm'; simp at hm'; omega
      · have hd : p - 1 ∣ 24 := ⟨s, by have := Nat.eq_of_mul_eq_mul_left hq.pos (show m * (s * (p - 1)) = m * 24 by rw [← mul_assoc, ← hs, mul_comm (p + 1), hm]; ring); linarith⟩
        have hm' := Nat.mem_divisors.mpr ⟨hd, by norm_num⟩; rw [hdiv] at hm'; simp at hm'; omega
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨⟨by norm_num, by simp [cardFactors_apply]⟩, by simp [cardFactors_apply]⟩
