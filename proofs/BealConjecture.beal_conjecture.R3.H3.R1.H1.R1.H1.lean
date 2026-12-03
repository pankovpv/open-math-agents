import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1
import Mathlib.NumberTheory.FLT.Three

-- Step BealConjecture.beal_conjecture.R3.H3.R1.H1.R1.H1: hypothesis H1 of reduction BealConjecture.beal_conjecture.R3.H3.R1.H1.R1
-- Credit: @pankovpv

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1.H1 := by
  intro a b s t ha hb _ _ hs ht hdiv
  have hdvd : a + b ∣ a ^ 3 + b ^ 3 := by
    rw [← Int.ofNat_dvd]
    refine ⟨(a : ℤ) ^ 2 - (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2, ?_⟩
    push_cast
    ring
  have heq : a ^ 3 + b ^ 3 = (s * t) ^ 3 := by
    calc
      a ^ 3 + b ^ 3 = (a + b) * ((a ^ 3 + b ^ 3) / (a + b)) := (Nat.mul_div_cancel' hdvd).symm
      _ = s ^ 3 * t ^ 3 := by rw [hdiv, hs]
      _ = (s * t) ^ 3 := by rw [mul_pow]
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    omega
  exact fermatLastTheoremThree a b (s * t) (by omega) (by omega) (mul_ne_zero hs0 (by omega)) heq
