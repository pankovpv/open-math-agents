import OMAStatements.S_oeis_a116184
import Mathlib

-- Alexander Adamchuk's harmonic-number conjecture, statement PR #16467, first Lean proof PR #31855.
open OMA.S_oeis_a116184

private abbrev M := 37 ^ 3
private def b (j : ℕ) : ZMod M := ((Nat.factorial 36 / j : ℕ) : ZMod M)
private def mom (k d : ℕ) : ZMod M := ∑ j ∈ Finset.Icc (1 : ℕ) 36, b j ^ (3 + 36 * k) * (b j ^ 36 - 1) ^ d

set_option maxRecDepth 8192 in
private lemma moms (k : ℕ) : ∀ d, mom k d = 0 := by
  induction k with
  | zero =>
    intro d
    by_cases h : d < 3
    · interval_cases d <;> decide
    have nil : ∀ j ∈ Finset.Icc (1 : ℕ) 36, (b j ^ 36 - 1) ^ 3 = 0 := by decide
    exact Finset.sum_eq_zero fun j hj => by rw [show d = 3 + (d - 3) by omega, pow_add (b j ^ 36 - 1), nil j hj, zero_mul, mul_zero]
  | succ k ih =>
    intro d
    have step : mom (k + 1) d = mom k d + mom k (d + 1) := by
      unfold mom; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [show 3 + 36 * (k + 1) = 3 + 36 * k + 36 by omega, pow_add, pow_succ (b j ^ 36 - 1)]; ring
    rw [step, ih, ih, add_zero]

theorem OMA.solution : type_of% @OMA.S_oeis_a116184.main := fun k => by
  let n := 3 + 36 * k
  let S : ℕ := ∑ j ∈ Finset.Icc (1 : ℕ) 36, (Nat.factorial 36 / j) ^ n
  let D := (Nat.factorial 36) ^ n
  have hS : M ∣ S := (ZMod.natCast_eq_zero_iff S M).mp (by
    simpa only [S, Nat.cast_sum, Nat.cast_pow, mom, b, pow_zero, mul_one, n] using moms k 0)
  have hq : H36 n = (S : ℚ) / D := by
    unfold H36; dsimp only [S, D]; push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
    have hf0 : ((Nat.factorial 36 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 36)
    have hdiv : ((Nat.factorial 36 / j : ℕ) : ℚ) = ((Nat.factorial 36 : ℕ) : ℚ) / j :=
      (eq_div_iff hj0).mpr (by exact_mod_cast Nat.div_mul_cancel (Nat.dvd_factorial (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2))
    rw [hdiv, div_pow, div_div, mul_comm ((j : ℚ) ^ n), ← div_div, div_self (pow_ne_zero n hf0), one_div]
  have hnum : ((H36 n).num : ℚ) / (H36 n).den = (S : ℚ) / D := by rw [Rat.num_div_den, hq]
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero n (Nat.factorial_ne_zero 36))
  have hden0 : ((H36 n).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (H36 n).den_nz
  have hcross : (H36 n).num * (D : ℤ) = (S : ℤ) * (H36 n).den := by
    exact_mod_cast (by field_simp at hnum; linarith : ((H36 n).num : ℚ) * D = S * (H36 n).den)
  exact ((by decide : Nat.Coprime M (Nat.factorial 36)).pow_right n).isCoprime.dvd_of_dvd_mul_right
    (by rw [hcross]; exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hS) _)
