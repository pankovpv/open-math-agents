import OMAStatements.S_oeis_a285473
import Mathlib

open OMA.S_oeis_a285473 PowerSeries

private lemma cnat (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : ℚ⟦X⟧) = C (OfNat.ofNat n : ℚ) := (map_ofNat C n).symm

theorem OMA.solution : type_of% @OMA.S_oeis_a285473.main := by
  have st (n : ℕ) (x y : ℤ) : state (n + 1) (x, y) = true ↔
      state n (x + 1, y) = false ∧ state n (x - 1, y) = false ∧ state n (x, y + 1) = false ∧ state n (x, y - 1) = false := by
    simp only [state, nbrs, List.countP_cons, List.countP_nil]
    cases state n (x, y) <;> cases state n (x + 1, y) <;> cases state n (x - 1, y) <;> cases state n (x, y + 1) <;> cases state n (x, y - 1) <;> decide
  let cross (x y : ℤ) := (x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (y = 0 ∧ (x = 1 ∨ x = -1))
  have oe (n : ℕ) (h : ∀ x y : ℤ, state (2 * n) (x, y) = true ↔ x = 0 ∧ y = 0) (x y : ℤ) : state (2 * n + 1) (x, y) = true ↔ ¬ cross x y := by
    rw [st]; simp only [Bool.eq_false_iff, ne_eq, h, cross]; omega
  have evs : ∀ n (x y : ℤ), state (2 * n) (x, y) = true ↔ x = 0 ∧ y = 0 := fun n => by
    induction n with
    | zero => intro x y; simp [state, Prod.ext_iff]
    | succ n ih => intro x y; rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, st]; simp only [Bool.eq_false_iff, ne_eq, oe n ih, not_not, cross]; omega
  have ev (n : ℕ) : a (2 * n) = 1 := by simp [a, evs, Finset.sum_ite_eq']
  have o9 (i : ℕ) : 9 * (a (2 * i + 1) : ℤ) + 1 = 100 ^ (i + 1) := by
    have geo : ∀ j, 9 * (∑ k ∈ Finset.range j, (10 : ℕ) ^ k) + 1 = 10 ^ j := fun j => by
      induction j with | zero => simp | succ j ih => rw [Finset.sum_range_succ, pow_succ]; omega
    have hv : a (2 * i + 1) = ∑ j ∈ Finset.range (2 * i + 2), 10 ^ j := by
      have h (j : ℕ) : state (2 * i + 1) ((j : ℤ), (j : ℤ)) = true := (oe i (evs i) _ _).2 (by dsimp [cross]; omega)
      simp [a, h, Nat.add_assoc]
    have h := geo (2 * i + 2); rw [← hv, show 2 * i + 2 = 2 * (i + 1) by omega, pow_mul] at h; exact_mod_cast h
  have hrec (n : ℕ) : (a (n + 4) : ℤ) = 101 * a (n + 2) - 100 * a n := by
    obtain ⟨i, rfl | rfl⟩ : ∃ i, n = 2 * i ∨ n = 2 * i + 1 := ⟨n / 2, by omega⟩
    · rw [show 2 * i + 4 = 2 * (i + 2) by omega, show 2 * i + 2 = 2 * (i + 1) by omega]; norm_num [ev]
    · rw [show 2 * i + 1 + 4 = 2 * (i + 2) + 1 by omega, show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by omega]
      have h0 := o9 i; have h1 := o9 (i + 1); have h2 := o9 (i + 2); simp only [pow_succ] at h0 h1 h2; linarith
  have cf (n : ℕ) : (a n : ℚ) = (4 + 5 * (-1) ^ n - (-2) ^ n * 5 ^ (1 + n) + 2 ^ n * 5 ^ (1 + n)) / 9 := by
    obtain ⟨i, rfl | rfl⟩ : ∃ i, n = 2 * i ∨ n = 2 * i + 1 := ⟨n / 2, by omega⟩
    · rw [ev]; norm_num [pow_mul]
    · have h : 9 * (a (2 * i + 1) : ℚ) + 1 = 100 ^ (i + 1) := by exact_mod_cast o9 i
      rw [pow_succ, show (100 : ℚ) ^ i = 4 ^ i * 25 ^ i by rw [← mul_pow]; norm_num] at h
      rw [show 1 + (2 * i + 1) = 2 * i + 2 by omega]; norm_num [pow_add, pow_mul]; linarith
  refine ⟨?_, cf, fun n hn => by obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩; simpa using hrec m⟩
  apply (PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).2
  rw [show A * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X)) = A - 101 * (X * (X * A)) + 100 * (X * (X * (X * (X * A)))) by ring]
  ext n; have cA (i : ℕ) : coeff i A = (a i : ℚ) := coeff_mk _ _
  rcases n with _ | _ | _ | _ | m
  all_goals simp only [map_add, map_sub, cnat, coeff_C_mul, coeff_succ_X_mul, coeff_zero_X_mul, cA, pow_succ, pow_zero, one_mul, mul_assoc, coeff_X, coeff_one]
  · norm_num [cf]
  · norm_num [cf]
  · norm_num [cf]
  · norm_num [cf]
  · have h : (a (m + 4) : ℚ) = 101 * a (m + 2) - 100 * a m := by exact_mod_cast hrec m
    simp at *; linarith
