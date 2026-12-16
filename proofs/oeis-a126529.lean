import OMAStatements.S_oeis_a126529
import Mathlib

open OMA.S_oeis_a126529 Finset PowerSeries

private def T : ℕ → Fin 8 → ℤ
  | 0, _ => 1
  | n + 1, d => ∑ e : Fin 8, if near d e then T n e else 0

theorem OMA.solution : type_of% @OMA.S_oeis_a126529.main := by
  have sc {n : ℕ} (f : (Fin (n + 1) → Fin 8) → ℤ) : ∑ y, f y = ∑ v : Fin 8, ∑ z : Fin n → Fin 8, f (Fin.cons v z) := by
    rw [← Fintype.sum_prod_type']; exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 8) _ _ fun _ => rfl).symm
  have cnt : ∀ n (d : Fin 8), (((univ : Finset (Fin (n + 1) → Fin 8)).filter (fun g => (List.ofFn g).IsChain near ∧ g 0 = d)).card : ℤ) = T n d := by
    have sel {n : ℕ} (d : Fin 8) (p : (Fin (n + 1) → Fin 8) → Prop) [DecidablePred p] :
        (∑ g, if p g ∧ g 0 = d then (1 : ℤ) else 0) = ∑ z : Fin n → Fin 8, if p (Fin.cons d z) then 1 else 0 := by
      rw [sc, sum_comm]; simp [@and_comm (p _), ite_and, sum_ite_eq']
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sel]
    intro n; induction n with
    | zero => simp [T, List.ofFn_succ]
    | succ n ih => intro d; rw [T, sc]; simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.isChain_cons_cons, ite_and, ← ih, sum_ite_irrel, sum_const_zero]
  have asuc (n : ℕ) : (a (n + 1) : ℤ) = ∑ d : Fin 8, T n d := by
    rw [← sum_congr rfl fun d _ => cnt n d, a, card_eq_sum_card_fiberwise (f := fun g => g 0) (t := univ) (by simp)]
    push_cast; exact sum_congr rfl fun _ _ => by rw [filter_filter]
  have Trec : ∀ n (d : Fin 8), T (n + 3) d = 7 * T (n + 2) d + 3 * T (n + 1) d - 4 * T n d := fun n => by
    induction n with
    | zero => decide
    | succ n ih =>
      intro d; change ∑ e, (if near d e then T (n + 3) e else 0) = 7 * (∑ e, if near d e then T (n + 2) e else 0) + 3 * (∑ e, if near d e then T (n + 1) e else 0) - 4 * (∑ e, if near d e then T n e else 0)
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun e _ => by split_ifs <;> simp [ih]
  have a0 : (a 0 : ℤ) = 1 := by decide
  have a1 : (a 1 : ℤ) = 8 := by rw [asuc]; decide
  have a2 : (a 2 : ℤ) = 58 := by rw [asuc]; decide
  have a3 : (a 3 : ℤ) = 426 := by rw [asuc]; decide
  have hrec (n : ℕ) (hn : 2 < n) : (a n : ℤ) = 7 * a (n - 1) + 3 * a (n - 2) - 4 * a (n - 3) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    change (a (m + 3) : ℤ) = 7 * a (m + 2) + 3 * a (m + 1) - 4 * a m
    cases m with
    | zero => norm_num [a0, a1, a2, a3]
    | succ m => change (a (m + 3 + 1) : ℤ) = 7 * a (m + 2 + 1) + 3 * a (m + 1 + 1) - 4 * a (m + 1); simp only [asuc, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, Trec]
  refine ⟨?_, hrec⟩
  set A : ℚ⟦X⟧ := mk (fun n => (a n : ℚ)) with hA
  rw [show A * (1 - 7 * X - 3 * X ^ 2 + 4 * X ^ 3 : ℚ⟦X⟧) = A - C (7 : ℚ) * (A * X ^ 1) - C (3 : ℚ) * (A * X ^ 2) + C (4 : ℚ) * (A * X ^ 3) by simp only [map_ofNat]; ring,
    show (1 + X - X ^ 2 : ℚ⟦X⟧) = 1 + X ^ 1 - X ^ 2 by ring]
  ext k; simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', hA, coeff_mk, coeff_one, coeff_X_pow]
  rcases Nat.lt_or_ge k 3 with h | h
  · interval_cases k <;> simp [show (a 0 : ℚ) = 1 by exact_mod_cast a0, show (a 1 : ℚ) = 8 by exact_mod_cast a1, show (a 2 : ℚ) = 58 by exact_mod_cast a2] <;> norm_num
  · have r' : (a k : ℚ) = 7 * a (k - 1) + 3 * a (k - 2) - 4 * a (k - 3) := by exact_mod_cast hrec k h
    simp only [show 1 ≤ k by omega, show 2 ≤ k by omega, show 3 ≤ k by omega, if_true, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, if_false]
    linear_combination r'
