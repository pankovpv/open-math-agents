import OMAStatements.S_oeis_a193237
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

open OMA.S_oeis_a193237 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a193237.main := by
  intro A S _ hS hA3S n
  have hmul : ∀ {p : ℕ} [Fact p.Prime] {f h : PowerSeries (ZMod p)} {r : ℕ},
      (∀ m, m % p = r → coeff m h = 0) → ∀ m, m % p = r → coeff m (f ^ p * h) = 0 := by
    intro p _ f h r hh m hm
    have hp : p.Prime := Fact.out
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun q hq => ?_
    have := Finset.mem_antidiagonal.mp hq
    by_cases hd : p ∣ q.1
    · obtain ⟨t, ht⟩ := hd
      rw [hh q.2 (by rw [show m = p * t + q.2 by omega, Nat.mul_add_mod] at hm; exact hm), mul_zero]
    · have hf : f ^ p = expand p hp.ne_zero (f.map (frobenius (ZMod p) p)) := by
        simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f := f) p hp.ne_zero).symm
      rw [hf, coeff_expand_of_not_dvd p hp.ne_zero _ hd, zero_mul]
  have htri (k : ℕ) : 8 * (k * (k + 1) / 2) + 1 = (2 * k + 1) ^ 2 := by
    have := Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd; nlinarith
  have hs0 : ∀ (p : ℕ), 0 < p → ∀ (m : ℕ), (∀ r < p, (8 * m + 1) % p = r * r % p → r = 0) →
      coeff m (map (Int.castRingHom (ZMod p)) S) = 0 := fun p hp m h => by
    rw [coeff_map, hS m, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with ht
    · have h8 := congrArg (· % p) (htri k)
      rw [ht, sq, Nat.mul_mod] at h8
      have h2k : (2 * k + 1) % p = 0 := h _ (Nat.mod_lt _ hp) h8
      rw [map_mul, map_natCast, ← ZMod.natCast_mod, h2k, Nat.cast_zero, zero_mul]
    · exact map_zero _
  constructor
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let a5 := map (Int.castRingHom (ZMod 5)) A
    let s5 := map (Int.castRingHom (ZMod 5)) S
    have hs5 (m : ℕ) (h0 : m % 5 ≠ 0) (h1 : m % 5 ≠ 1) : coeff m s5 = 0 :=
      hs0 5 (by decide) m fun r hr h => by interval_cases r <;> omega
    have ha5 : a5 = (a5 ^ 2) ^ 5 * s5 ^ 3 := by
      have h1 : a5 ^ 3 * s5 = 1 := by rw [← map_pow, ← map_mul, hA3S, map_one]
      calc a5 = a5 * (a5 ^ 3 * s5) ^ 3 := by rw [h1, one_pow, mul_one]
        _ = (a5 ^ 2) ^ 5 * s5 ^ 3 := by ring
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp ?_
    change coeff (5 * n + 4) a5 = 0
    rw [ha5]
    refine hmul (r := 4) (fun m hm => ?_) (5 * n + 4) (by omega)
    rw [show s5 ^ 3 = s5 * (s5 * s5) by ring, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have := Finset.mem_antidiagonal.mp hp
    by_cases h1 : p.1 % 5 = 0 ∨ p.1 % 5 = 1
    · rw [coeff_mul, Finset.sum_eq_zero fun q hq => by
        have := Finset.mem_antidiagonal.mp hq
        by_cases h2 : q.1 % 5 = 0 ∨ q.1 % 5 = 1
        · rw [hs5 q.2 (by omega) (by omega), mul_zero]
        · rw [hs5 q.1 (by omega) (by omega), zero_mul], mul_zero]
    · rw [hs5 p.1 (by omega) (by omega), zero_mul]
  · have : Fact (Nat.Prime 7) := ⟨by decide⟩
    let a7 := map (Int.castRingHom (ZMod 7)) A
    let s7 := map (Int.castRingHom (ZMod 7)) S
    have hs7 (m : ℕ) (h0 : m % 7 ≠ 0) (h1 : m % 7 ≠ 1) (h3 : m % 7 ≠ 3) : coeff m s7 = 0 :=
      hs0 7 (by decide) m fun r hr h => by interval_cases r <;> omega
    have ha7 : a7 = a7 ^ 7 * s7 ^ 2 := by
      have h1 : a7 ^ 3 * s7 = 1 := by rw [← map_pow, ← map_mul, hA3S, map_one]
      calc a7 = a7 * (a7 ^ 3 * s7) ^ 2 := by rw [h1, one_pow, mul_one]
        _ = a7 ^ 7 * s7 ^ 2 := by ring
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp ?_
    change coeff (7 * n + 5) a7 = 0
    rw [ha7]
    refine hmul (r := 5) (fun m hm => ?_) (7 * n + 5) (by omega)
    rw [sq, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have := Finset.mem_antidiagonal.mp hp
    by_cases h1 : p.1 % 7 = 0 ∨ p.1 % 7 = 1 ∨ p.1 % 7 = 3
    · rw [hs7 p.2 (by omega) (by omega) (by omega), mul_zero]
    · rw [hs7 p.1 (by omega) (by omega) (by omega), zero_mul]
