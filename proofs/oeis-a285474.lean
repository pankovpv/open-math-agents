import OMAStatements.S_oeis_a285474
import Mathlib

open OMA.S_oeis_a285474 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a285474.main := by
  have st (n : ℕ) (x y : ℤ) : state (n + 1) (x, y) = true ↔
      state n (x + 1, y) = false ∧ state n (x - 1, y) = false ∧ state n (x, y + 1) = false ∧ state n (x, y - 1) = false := by
    simp only [state, nbrs, List.countP_cons, List.countP_nil]
    cases state n (x, y) <;> cases state n (x + 1, y) <;> cases state n (x - 1, y) <;>
      cases state n (x, y + 1) <;> cases state n (x, y - 1) <;> decide
  let cr (x y : ℤ) : Prop := (x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (y = 0 ∧ (x = 1 ∨ x = -1))
  have oe (n : ℕ) (h : ∀ x y : ℤ, state (2 * n) (x, y) = true ↔ x = 0 ∧ y = 0) (x y : ℤ) :
      state (2 * n + 1) (x, y) = true ↔ ¬ cr x y := by rw [st]; simp only [Bool.eq_false_iff, ne_eq, h, cr]; omega
  have es : ∀ n (x y : ℤ), state (2 * n) (x, y) = true ↔ x = 0 ∧ y = 0 := fun n => by
    induction n with
    | zero => intro x y; simp [state, Prod.ext_iff]
    | succ n ih => intro x y; rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, st]
                   simp only [Bool.eq_false_iff, ne_eq, oe n ih, not_not, cr]; omega
  have cf (n : ℕ) : (a n : ℚ) = (-1 - (-10) ^ n + (-1) ^ n + 19 * 10 ^ n) / 18 := by
    obtain ⟨i, rfl | rfl⟩ : ∃ i, n = 2 * i ∨ n = 2 * i + 1 := ⟨n / 2, by omega⟩
    · rw [show a (2 * i) = 10 ^ (2 * i) by simp [a, es, Finset.sum_ite_eq']]; push_cast; norm_num [pow_mul]; ring
    · have h := geom_sum_mul (10 : ℚ) (2 * i + 2)
      rw [show 2 * i + 2 = 2 * i + 1 + 1 by omega, pow_succ, pow_succ, pow_mul] at h
      have ov : a (2 * i + 1) = ∑ j ∈ Finset.range (2 * i + 2), 10 ^ j := by
        have h' (j : ℕ) : state (2 * i + 1) (j, j) = true := (oe i (es i) _ _).2 (by dsimp [cr]; omega)
        simpa only [a, h', if_true, show 2 * i + 2 - 1 = 2 * i + 1 by omega, show 2 * i + 1 + 1 = 2 * i + 2 by omega] using
          Finset.sum_range_reflect (fun k : ℕ => (10 : ℕ) ^ k) (2 * i + 2)
      rw [ov]; push_cast; norm_num [pow_add, pow_mul] at h ⊢; linarith
  have rc (n : ℕ) : (a (n + 4) : ℤ) = 101 * a (n + 2) - 100 * a n := by
    exact_mod_cast (by rw [cf, cf, cf]; norm_num [pow_add]; ring : (a (n + 4) : ℚ) = 101 * a (n + 2) - 100 * a n)
  refine ⟨?_, cf, fun n hn => by obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩; simpa using rc m⟩
  apply (PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).2
  rw [show A * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X)) = A - 101 * (X * (X * A)) + 100 * (X * (X * (X * (X * A)))) by ring]
  have co (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : ℚ⟦X⟧) = C (OfNat.ofNat n : ℚ) := (map_ofNat C n).symm
  have cA (i : ℕ) : coeff i A = (a i : ℚ) := coeff_mk _ _
  ext n; rcases n with _ | _ | _ | _ | m
  all_goals simp only [map_add, map_sub, co, coeff_C_mul, coeff_succ_X_mul, coeff_zero_X_mul, cA, pow_succ, pow_zero, one_mul, coeff_X, coeff_one]
  · norm_num [cf]
  · norm_num [cf]
  · norm_num [cf]
  · norm_num [cf]
  · have h : (a (m + 4) : ℚ) = 101 * a (m + 2) - 100 * a m := by exact_mod_cast rc m
    simp at *; linarith
