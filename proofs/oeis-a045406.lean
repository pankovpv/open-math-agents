import OMAStatements.S_oeis_a045406
import Mathlib

-- Proof of R. J. Mathar's conjecture in OEIS A045406 (statement by @ivillar).

open Finset Nat OMA.S_oeis_a045406

private def G (V : ℕ → ℤ) (m : ℕ) : ℤ := ∑ j ∈ range (m + 2), V j * s (m + 1) j

private lemma G_step (V : ℕ → ℤ) (m : ℕ) : G V (m + 1) = G (fun j => V (j + 1)) m - ((m : ℤ) + 1) * G V m := by
  have e1 : ∑ j ∈ range (m + 2), V j * s (m + 1) j = ∑ j ∈ range (m + 2), V (j + 1) * s (m + 1) (j + 1) := by
    rw [sum_range_succ' (fun j => V j * s (m + 1) j) (m + 1), sum_range_succ (fun j => V (j + 1) * s (m + 1) (j + 1)) (m + 1)]
    simp [s, stirlingFirst_eq_zero_of_lt (show m + 1 < m + 2 by omega), stirlingFirst_succ_zero]
  unfold G
  rw [sum_range_succ' (fun j => V j * s (m + 2) j), show s (m + 2) 0 = 0 by simp [s, stirlingFirst_succ_zero],
    e1, mul_sum, ← sum_sub_distrib, mul_zero, add_zero]
  refine sum_congr rfl fun j _ => ?_
  have : s (m + 2) (j + 1) = s (m + 1) j - (m + 1) * s (m + 1) (j + 1) := by
    unfold s; rw [stirlingFirst_succ_succ]; push_cast; ring
  rw [this]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a045406.main := fun n hn => by
  let Δ (V : ℕ → ℤ) (j : ℕ) := V (j + 1) - V j
  let L (F : ℕ → ℤ) (m : ℕ) := F (m + 1) + (m : ℤ) * F m
  have glin (V : ℕ → ℤ) (m : ℕ) : G (Δ V) m = L (G V) m := by
    have h : G (Δ V) m = G (fun j => V (j + 1)) m - G V m := by
      unfold G Δ; rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    simp only [L]; rw [h, G_step]; ring
  have g1 : ∀ m, G (fun _ => 1) (m + 1) = 0 := fun m => by
    induction m with | zero => rw [G_step]; ring | succ m ih => rw [G_step, ih]; ring
  have g2 (m : ℕ) : G (fun _ => 2) (m + 1) = 0 := by
    have : G (fun _ => 2) (m + 1) = 2 * G (fun _ => 1) (m + 1) := by unfold G; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [this, g1, mul_zero]
  have ha (k : ℕ) : a (k + 2) = G (fun j : ℕ => (j : ℤ) ^ 2) k := by
    unfold a G
    rw [show k + 2 - 1 = k + 1 by omega, show Icc 1 (k + 1) = Ico 1 (k + 2) by ext; simp; omega,
      sum_Ico_eq_sum_range, sum_range_succ' (fun j => ((j : ℕ) : ℤ) ^ 2 * s (k + 1) j)]
    simp only [show k + 1 + 1 - 1 = k + 1 by omega, cast_zero, zero_pow two_ne_zero, zero_mul, add_zero]
    exact sum_congr rfl fun j _ => by rw [add_comm 1 j]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  simp only [show k + 5 - 1 = k + 2 + 2 by omega, show k + 5 - 2 = k + 1 + 2 by omega, show k + 5 = k + 3 + 2 by omega, ha]
  have hz : L (L (G (fun j : ℕ => (j : ℤ) ^ 2))) (k + 1) = 0 := by
    rw [show L (G (fun j : ℕ => (j : ℤ) ^ 2)) = G (Δ (fun j : ℕ => (j : ℤ) ^ 2)) from (funext (glin _)).symm,
      ← glin, show Δ (Δ (fun j : ℕ => (j : ℤ) ^ 2)) = fun _ => 2 by funext j; simp only [Δ]; push_cast; ring, g2]
  simp only [L] at hz; linear_combination (norm := (push_cast; ring_nf)) hz
