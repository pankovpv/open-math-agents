import OMAStatements.S_oeis_a368633
import Mathlib

open OMA.S_oeis_a368633 PowerSeries Finset

private def b : ℕ → ℤ
  | 0 => 1
  | n + 1 => (2 - (-1) ^ n) * ∑ i : Fin (n + 1), b i * b (n - i)
decreasing_by all_goals (have := i.isLt; omega)

private lemma sym (f : ℕ → ZMod 2) (m : ℕ) :
    ∑ p ∈ antidiagonal m, f p.1 * f p.2 = if Even m then f (m / 2) * f (m / 2) else 0 := by
  induction m using Nat.twoStepInduction generalizing f with
  | zero => simp
  | one =>
    rw [Finset.Nat.sum_antidiagonal_succ (f := fun p => f p.1 * f p.2)]
    simpa [mul_comm (f 1)] using CharTwo.add_self_eq_zero (f 0 * f 1)
  | more n ih _ =>
    rw [Finset.Nat.sum_antidiagonal_succ (f := fun p => f p.1 * f p.2),
      Finset.Nat.sum_antidiagonal_succ' (f := fun p => f (p.1 + 1) * f p.2)]
    simp only [mul_comm (f (n + 2)) (f 0), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [ih fun j => f (j + 1)]
    simp [show (n + 2) / 2 = n / 2 + 1 by omega, show Even (n + 2) ↔ Even n by simp [Nat.even_iff]]

theorem OMA.solution : type_of% @OMA.S_oeis_a368633.main := by
  refine ⟨⟨mk b, ?_⟩, fun A h n => ?_⟩
  · ext (_ | n)
    · simp [mul_assoc, b]
    · rw [← map_pow, map_sub, map_add, mul_assoc, coeff_succ_X_mul, coeff_rescale,
        show (2 : ℤ⟦X⟧) = C 2 by simp, coeff_C_mul, coeff_succ_X_mul, pow_two, coeff_mul]
      simp only [coeff_mk, coeff_one, Nat.succ_ne_zero, if_false, zero_add]
      rw [b, Fin.sum_univ_eq_sum_range fun i => b i * b (n - i), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; ring
  · suffices Odd (coeff n A) ↔ ∃ k, n + 1 = 2 ^ k by
      rw [this]; exact ⟨fun ⟨k, hk⟩ => ⟨k, by omega⟩, fun ⟨k, hk⟩ => ⟨k, by have := Nat.one_le_two_pow (n := k); omega⟩⟩
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => by
          have h0 : coeff 0 A = 1 := by conv_lhs => rw [h]; simp [mul_assoc]
          rw [h0]; decide⟩
      | succ n =>
        have cr : coeff (n + 1) A = (2 - (-1) ^ n) * ∑ p ∈ antidiagonal n, coeff p.1 A * coeff p.2 A := by
          conv_lhs => rw [h]
          rw [← map_pow, map_sub, map_add, mul_assoc, coeff_succ_X_mul, coeff_rescale,
            show (2 : ℤ⟦X⟧) = C 2 by simp, coeff_C_mul, coeff_succ_X_mul, pow_two, coeff_mul]; simp; ring
        rw [cr, Int.odd_mul, and_iff_right (by rcases neg_one_pow_eq_or ℤ n with h1 | h1 <;> rw [h1] <;> decide),
          ← ZMod.intCast_eq_one_iff_odd]
        push_cast; rw [sym (fun i => ((coeff i A : ℤ) : ZMod 2)) n]
        split_ifs with he
        · obtain ⟨m, rfl⟩ := he
          rw [show (m + m) / 2 = m by omega, ← Int.cast_mul, ZMod.intCast_eq_one_iff_odd, Int.odd_mul, and_self, ih m (by omega)]
          exact ⟨fun ⟨k, hk⟩ => ⟨k + 1, by rw [pow_succ]; omega⟩, fun ⟨k, hk⟩ => match k with
            | 0 => by simp at hk | k + 1 => ⟨k, by rw [pow_succ] at hk; omega⟩⟩
        · simp only [zero_ne_one, false_iff]
          rintro ⟨_ | k, hk⟩
          · simp at hk
          · exact he ⟨2 ^ k - 1, by rw [pow_succ] at hk; have := Nat.one_le_two_pow (n := k); omega⟩
