import OMAStatements.S_oeis_a066357
import Mathlib.Tactic.Zify

/-!
Clément Garrot's argument for OEIS A066357.
First Lean proof: @treybeathard-jpg in #10635.
Previous revisions: @colorcatalyst and @matteson.
-/

open Nat OMA.S_oeis_a066357

private def od : ℕ → ℕ
  | 0 => 1
  | n + 1 => (2 * n + 1) * od n

private lemma fs (n : ℕ) : (2 * n)! = 2 ^ n * n ! * od n ∧ Odd (od n) := by
  induction n with
  | zero => exact ⟨rfl, by decide⟩
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, factorial_succ, factorial_succ, ih.1]
    simp only [od, factorial_succ, pow_succ']
    exact ⟨by ring, (odd_two_mul_add_one n).mul ih.2⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a066357.main := fun n => by
  have cmf (m : ℕ) : m.centralBinom * m ! = 2 ^ m * od m := by
    have h := choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    rw [show 2 * m - m = m by omega, ← centralBinom_eq_two_mul_choose, (fs m).1] at h
    exact Nat.eq_of_mul_eq_mul_right (factorial_pos m) (by linarith)
  have h1 : (n + 1) * (catalan (2 * n + 1) + 2 * catalan (2 * n)) = 3 * (2 * n).centralBinom :=
    Nat.eq_of_mul_eq_mul_left (show 0 < 2 * (2 * n + 1) by omega) (by
      linear_combination (2 * n + 1) * succ_mul_catalan_eq_centralBinom (2 * n + 1) +
        succ_mul_centralBinom_succ (2 * n) + 4 * (n + 1) * succ_mul_catalan_eq_centralBinom (2 * n))
  have h2 := succ_mul_catalan_eq_centralBinom n
  have h3 : (2 * n).centralBinom * od n ^ 2 = n.centralBinom * od (2 * n) := by
    have h := cmf (2 * n); rw [(fs n).1] at h
    exact Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ n * factorial n by positivity) (by
      linear_combination od n * h - 2 ^ n * od (2 * n) * cmf n)
  let d : ℤ := od n; let e : ℤ := od (2 * n); let t := 3 * e - 2 ^ (2 * n + 1) * d ^ 2
  have ht : Odd t := by simp [t, parity_simps]; exact (by decide : Odd (3 : ℤ)).mul (fs (2 * n)).2.natCast
  have hc : (catalan n : ℤ) ≠ 0 := by exact_mod_cast (show catalan n ≠ 0 from fun h => by simp [h, (Nat.centralBinom_pos n).ne] at h2)
  have heq : a n * d ^ 2 = catalan n * t := by
    apply mul_left_cancel₀ (show (n : ℤ) + 1 ≠ 0 by omega)
    dsimp [a, d, e, t]; zify at h1 h2 h3
    linear_combination (od n : ℤ) ^ 2 * h1 + 3 * h3 - 3 * (od (2 * n) : ℤ) * h2
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht
  have ha : a n ≠ 0 := fun h => mul_ne_zero hc ht0 (by simpa [h] using heq.symm)
  have fmo (x y : ℤ) (hx : x ≠ 0) (hy : Odd y) : (x * y).natAbs.factorization 2 = x.natAbs.factorization 2 := by
    have hya := Int.natAbs_odd.2 hy
    simp [Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.2 hx) hya.pos.ne', Nat.factorization_eq_zero_of_not_dvd hya.not_two_dvd_nat]
  refine ⟨ha, ?_⟩
  have h := congrArg (fun x : ℤ => x.natAbs.factorization 2) heq
  rw [fmo _ _ ha (fs n).2.natCast.pow, fmo _ _ hc ht, Int.natAbs_natCast] at h; exact h
