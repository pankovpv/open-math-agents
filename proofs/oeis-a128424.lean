import OMAStatements.S_oeis_a128424
import Mathlib

open OMA.S_oeis_a128424 PowerSeries

private def b : ℕ → ℕ
  | 0 => 4
  | 1 => 6
  | 2 => 9
  | n + 3 => b (n + 2) + b n

private def err (n : ℕ) : ℤ := (b n : ℤ) ^ 2 + (b (n + 1) : ℤ) ^ 2 + (b n : ℤ) * b (n + 1) - (b (n + 2) : ℤ) ^ 2
private def lm (n : ℕ) : ℤ := 3 * ((b n : ℤ) + b (n + 1)) - 2 * b (n + 2)
private def um (n : ℕ) : ℤ := 4 * (b (n + 2) : ℤ) - 3 * ((b n : ℤ) + b (n + 1))
private def Win (X : ℕ → ℤ) (n : ℕ) : Prop :=
  0 ≤ X n ∧ X n ≤ X (n + 1) ∧ X (n + 1) ≤ X (n + 2) ∧ -X n ≤ err n ∧ err n ≤ X n ∧
  -X (n + 1) ≤ err (n + 1) ∧ err (n + 1) ≤ X (n + 1) ∧ -X (n + 2) ≤ err (n + 2) ∧ err (n + 2) ≤ X (n + 2)

private lemma aeq : ∀ n : ℕ, a (n + 4) = b n + 1
  | 0 | 1 => by decide +kernel
  | n + 2 => by
    have bnd (X : ℕ → ℤ) (hX : ∀ k, X (k + 3) = X (k + 2) + X k) (h0 : Win X 0) : -X n ≤ err n ∧ err n ≤ X n := by
      have h : ∀ j, Win X j := fun j => by
        induction j with
        | zero => exact h0
        | succ j hj =>
          have := hX j; have : err (j + 3) = err j - err (j + 1) := by simp only [err, Nat.add_assoc, Nat.reduceAdd, b, Nat.cast_add]; ring
          simp only [Win, Nat.add_assoc, Nat.reduceAdd] at hj ⊢; omega
      exact ⟨(h n).2.2.2.1, (h n).2.2.2.2.1⟩
    have hl := (bnd lm (fun k => by simp only [lm, Nat.add_assoc, b, Nat.cast_add]; ring) (by unfold Win; decide +kernel)).1
    have hu := (bnd um (fun k => by simp only [um, Nat.add_assoc, b, Nat.cast_add]; ring) (by unfold Win; decide +kernel)).2
    unfold lm err at hl; unfold um err at hu
    have sb : (b (n + 2) + 1) ^ 2 ≤ (b n + 1) ^ 2 + (b (n + 1) + 1) ^ 2 + (b (n + 1) + 1) * (b n + 1) ∧
        (b n + 1) ^ 2 + (b (n + 1) + 1) ^ 2 + (b (n + 1) + 1) * (b n + 1) < (b (n + 2) + 2) ^ 2 := by zify; exact ⟨by nlinarith, by nlinarith⟩
    change Nat.sqrt (a ((n + 1) + 4) ^ 2 + a (n + 4) ^ 2 + a ((n + 1) + 4) * a (n + 4)) = b (n + 2) + 1
    rw [aeq (n + 1), aeq n, add_comm ((b (n + 1) + 1) ^ 2) ((b n + 1) ^ 2)]
    have := Nat.le_sqrt'.mpr sb.1; have := Nat.sqrt_lt'.mpr sb.2; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a128424.main := by
  have hrec (n : ℕ) (h : 7 < n) : (a n : ℤ) = 2 * a (n - 1) - a (n - 2) + a (n - 3) - a (n - 4) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
    change (a ((k + 4) + 4) : ℤ) = 2 * a ((k + 3) + 4) - a ((k + 2) + 4) + a ((k + 1) + 4) - a (k + 4)
    simp only [aeq, Nat.cast_add, Nat.cast_one]
    rw [show b (k + 4) = b (k + 3) + b (k + 1) from rfl, show b (k + 3) = b (k + 2) + b k from rfl]; push_cast; ring
  refine ⟨hrec, ?_⟩
  let A : ℤ⟦X⟧ := mk fun n => (a n : ℤ)
  change _ * A = _
  rw [show (1 - X) * (1 - X - X ^ 3) * A = A - (A * X ^ 1 + A * X ^ 1) + A * X ^ 2 - A * X ^ 3 + A * X ^ 4 by ring,
    show (X : ℤ⟦X⟧) * (1 + X - 2 * X ^ 2 + X ^ 3 - 2 * X ^ 4 + X ^ 5 - X ^ 6) = C (1 : ℤ) * X ^ 1 + C 1 * X ^ 2 - C 2 * X ^ 3 + C 1 * X ^ 4 - C 2 * X ^ 5 + C 1 * X ^ 6 - C 1 * X ^ 7 by simp only [map_ofNat, map_one]; ring]
  ext n; simp only [map_sub, map_add, coeff_C_mul_X_pow]; simp only [coeff_mul_X_pow', A, coeff_mk]
  by_cases hn : n ≤ 7
  · interval_cases n <;> decide +kernel
  · simp (disch := omega) only [if_pos, if_neg]; linarith [hrec n (by omega)]
