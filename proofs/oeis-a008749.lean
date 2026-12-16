import OMAStatements.S_oeis_a008749
import Mathlib

open PowerSeries OMA.S_oeis_a008749

theorem OMA.solution : type_of% @OMA.S_oeis_a008749.main := fun f h => by
  have ct (c : ℤ) (i m : ℕ) (φ : ℤ⟦X⟧) : coeff m (((c : ℤ) : ℤ⟦X⟧) * X ^ i * φ) = if i ≤ m then c * coeff (m - i) φ else 0 := by
    rw [mul_assoc, ← eq_intCast (C : ℤ →+* ℤ⟦X⟧) c, coeff_C_mul, coeff_X_pow_mul']; split_ifs <;> simp
  have hT : ((1 : ℤ) : ℤ⟦X⟧) * X ^ 0 * f + ((-1 : ℤ) : ℤ⟦X⟧) * X ^ 1 * f + ((-1 : ℤ) : ℤ⟦X⟧) * X ^ 2 * f
      + ((1 : ℤ) : ℤ⟦X⟧) * X ^ 4 * f + ((1 : ℤ) : ℤ⟦X⟧) * X ^ 5 * f + ((-1 : ℤ) : ℤ⟦X⟧) * X ^ 6 * f
      = ((1 : ℤ) : ℤ⟦X⟧) * X ^ 0 * 1 + ((1 : ℤ) : ℤ⟦X⟧) * X ^ 6 * 1 := by linear_combination (norm := (push_cast; ring)) h
  have key (m : ℕ) := by simpa only [map_add, ct, coeff_one] using congrArg (coeff m) hT
  have h0 := key 0; have h1 := key 1; have h2 := key 2; have h3 := key 3; have h4 := key 4; have h5 := key 5; have h6 := key 6
  norm_num [-PowerSeries.coeff_zero_eq_constantCoeff] at h0 h1 h2 h3 h4 h5 h6
  refine ⟨by linarith, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 6 with hn | hn
    · interval_cases n <;> simp [-PowerSeries.coeff_zero_eq_constantCoeff, bSeq] <;> linarith
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
      have hk := key (k + 7); simp at hk
      have hid : (bSeq (k + 6) : ℤ) = bSeq (k + 4) + bSeq (k + 3) - bSeq (k + 1) := by
        change ((2 * ((k + 5) / 6) + 1 + if (k + 5 + 2) % 6 = 0 then 2 else 0 : ℕ) : ℤ) =
          (2 * ((k + 3) / 6) + 1 + if (k + 3 + 2) % 6 = 0 then 2 else 0 : ℕ) +
          (2 * ((k + 2) / 6) + 1 + if (k + 2 + 2) % 6 = 0 then 2 else 0 : ℕ) -
          (2 * (k / 6) + 1 + if (k + 2) % 6 = 0 then 2 else 0 : ℕ)
        push_cast; split_ifs <;> omega
      have i4 := ih (k + 4) (by omega); have i3 := ih (k + 3) (by omega); have i1 := ih (k + 1) (by omega)
      linarith
