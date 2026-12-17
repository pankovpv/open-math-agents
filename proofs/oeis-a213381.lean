import OMAStatements.S_oeis_a213381
import Mathlib

-- Following @Mapika (#13393), with Robert Israel's argument retained.

open OMA.S_oeis_a213381

theorem OMA.solution : type_of% @OMA.S_oeis_a213381.main := by
  refine ⟨fun n => ?_, fun n h => ?_, fun p hp h2 => ?_⟩
  · have h2d : (n + 2) ∣ n ^ n ↔ (n + 2) ∣ 2 ^ n := by
      rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
      have hn : ((n : ℕ) : ZMod (n + 2)) = -2 := by
        have : ((n + 2 : ℕ) : ZMod (n + 2)) = 0 := ZMod.natCast_self _
        push_cast at this; linear_combination this
      push_cast; rw [hn, neg_pow]; exact (isUnit_neg_one.pow n).mul_right_eq_zero
    rw [a, ← Nat.dvd_iff_mod_eq_zero, h2d, Nat.dvd_prime_pow Nat.prime_two]
    constructor
    · rintro ⟨j, hj, he⟩
      rcases j with _ | _ | x
      · simp at he
      · simp at he; omega
      · exact ⟨x, by rw [show x + 2 = x + 1 + 1 by rfl]; omega⟩
    · rintro ⟨x, rfl⟩
      have h1 : x < 2 ^ x := Nat.lt_two_pow_self
      have h2 : 2 ^ (x + 2) = 4 * 2 ^ x := by ring
      exact ⟨x + 2, by rw [h2]; omega, by rw [h2]; omega⟩
  · obtain ⟨q, hq | hq, rfl⟩ := h
    · subst hq; decide
    · unfold a; by_cases h3 : q = 3; · subst h3; norm_num
      have hq2 := hq.two_le; have := Fact.mk hq
      have hm3 : (3 * q - 2) ^ (3 * q - 2) ≡ 3 * q - 2 [MOD 3] := by
        unfold Nat.ModEq; rw [Nat.pow_mod, show (3 * q - 2) % 3 = 1 by omega, one_pow]; norm_num
      have hmq : (3 * q - 2) ^ (3 * q - 2) ≡ 3 * q - 2 [MOD q] := by
        rw [← ZMod.natCast_eq_natCast_iff]; push_cast
        by_cases h0 : ((3 * q - 2 : ℕ) : ZMod q) = 0
        · rw [h0, zero_pow (by omega)]
        · calc ((3 * q - 2 : ℕ) : ZMod q) ^ (3 * q - 2) = ((3 * q - 2 : ℕ) : ZMod q) ^ (3 * (q - 1) + 1) := by rw [show 3 * q - 2 = 3 * (q - 1) + 1 by omega]
            _ = (((3 * q - 2 : ℕ) : ZMod q) ^ (q - 1)) ^ 3 * (3 * q - 2 : ℕ) := by ring
            _ = _ := by rw [ZMod.pow_card_sub_one_eq_one h0, one_pow, one_mul]
      have hcop : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three hq).mpr fun h => h3 h.symm
      have hm := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm3, hmq⟩
      rw [show 3 * q - 2 + 2 = 3 * q by omega]; unfold Nat.ModEq at hm; rw [hm]; exact Nat.mod_eq_of_lt (by omega)
  · have := Fact.mk hp; have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
    rw [a, show p - 2 + 2 = p by omega, ← Nat.mod_eq_of_lt (show (p - 1) / 2 < p by omega), ← ZMod.natCast_eq_natCast_iff']
    have hy : ((p - 2 : ℕ) : ZMod p) = -2 := by rw [Nat.cast_sub (by omega), ZMod.natCast_self]; push_cast; ring
    have hyne : (-2 : ZMod p) ≠ 0 := neg_ne_zero.mpr ((ZMod.isUnit_iff_coprime 2 p).mpr (Nat.coprime_two_left.mpr (hp.odd_of_ne_two h2))).ne_zero
    have hhalf : (((p - 1) / 2 : ℕ) : ZMod p) * 2 = -1 := by
      rw [← Nat.cast_ofNat (R := ZMod p) (n := 2), ← Nat.cast_mul, show (p - 1) / 2 * 2 = p - 1 by omega, Nat.cast_sub (by omega), ZMod.natCast_self]; simp
    push_cast; rw [hy]; apply mul_right_cancel₀ hyne
    rw [← pow_succ, show p - 2 + 1 = p - 1 by omega, ZMod.pow_card_sub_one_eq_one hyne]; linear_combination hhalf
