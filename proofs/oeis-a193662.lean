import OMAStatements.S_oeis_a193662
import Mathlib

-- Proof of R. J. Mathar's conjecture in OEIS A193662 (statement by @ivillar).

open Polynomial OMA.S_oeis_a193662

theorem OMA.solution : type_of% @OMA.S_oeis_a193662.main := fun n hn => by
  have r_pow : ∀ m, r (m + 1) = 2 ^ m := fun m => by
    induction m with
    | zero => rw [r.eq_2]; simp [r.eq_1]
    | succ m ih =>
      rw [r.eq_2 (m + 1), Fin.sum_univ_succ, Fin.val_zero, Nat.sub_zero,
        show ∑ i : Fin (m + 1), r (m + 1 - ((Fin.succ i : Fin (m + 2)) : ℕ)) = r (m + 1) by
          rw [r.eq_2 m]; exact Finset.sum_congr rfl fun i _ => by rw [Fin.val_succ]; congr 1; omega, ih]; ring
  have L_deg : ∀ m, (L m).natDegree ≤ m ∧ (L (m + 1)).natDegree ≤ m + 1 := fun m => by
    induction m with
    | zero => exact ⟨by simp [L], natDegree_X_le⟩
    | succ m ih =>
      have hX : (X : ℤ[X]).natDegree ≤ 1 := natDegree_X_le
      exact ⟨ih.2, (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))⟩
  have L_top (m : ℕ) : (L (m + 2)).coeff (m + 2) = (L (m + 1)).coeff (m + 1) := by
    show (X * L (m + 1) + L m).coeff (m + 2) = _
    rw [coeff_add, coeff_X_mul, coeff_eq_zero_of_natDegree_lt (p := L m) (by have := (L_deg m).1; omega), add_zero]
  let ev (m : ℕ) : ℚ := eval₂ (Int.castRingHom ℚ) (1 / 2) (L m)
  have ev_rec (m : ℕ) : ev (m + 2) = 1 / 2 * ev (m + 1) + ev m := by simp only [ev, L, eval₂_add, eval₂_mul, eval₂_X]
  have key (m : ℕ) : 2 * (a (m + 1) : ℚ) = 2 ^ (m + 1) * ev (m + 1) + ((L (m + 1)).coeff (m + 1) : ℚ) := by
    unfold a; dsimp only [ev]
    rw [eval₂_eq_sum_range' (n := m + 2) _ (by have := (L_deg m).2; omega)]; simp only [eq_intCast]; push_cast
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    have hsum : 2 * ∑ x ∈ Finset.range (m + 1), ((L (m + 1)).coeff x : ℚ) * (r (m + 1 - x) : ℚ) =
        2 ^ (m + 1) * ∑ x ∈ Finset.range (m + 1), ((L (m + 1)).coeff x : ℚ) * (1 / 2) ^ x := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨t, rfl⟩ : ∃ t, m = k + t := ⟨m - k, by have := Finset.mem_range.mp hk; omega⟩
      rw [show k + t + 1 - k = t + 1 by omega, r_pow]; push_cast
      have e : (2 : ℚ) ^ (k + t + 1) * (1 / 2) ^ k = 2 ^ (t + 1) := by
        rw [show k + t + 1 = t + 1 + k by ring, pow_add, mul_assoc, ← mul_pow]; norm_num
      linear_combination (-((L (k + t + 1)).coeff k : ℚ)) * e
    rw [Nat.sub_self, r.eq_1]; push_cast
    have e1 : (2 : ℚ) ^ (m + 1) * (1 / 2) ^ (m + 1) = 1 := by rw [← mul_pow]; norm_num
    linear_combination hsum - ((L (m + 1)).coeff (m + 1) : ℚ) * e1
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  rw [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega, show k + 4 - 3 = k + 1 by omega]
  have h4 := key (k + 3); have h3 := key (k + 2); have h2 := key (k + 1)
  rw [L_top (k + 2), L_top (k + 1), L_top k] at h4
  rw [L_top (k + 1), L_top k] at h3
  rw [L_top k] at h2
  have h : (a (k + 4) : ℚ) = 2 * a (k + 3) + 3 * a (k + 2) - 4 * a (k + 1) := by
    linear_combination (h4 - 2 * h3 - 3 * h2 + 4 * key k + 2 ^ (k + 4) * ev_rec (k + 2) - 2 ^ (k + 3) * ev_rec (k + 1)) / 2
  exact_mod_cast h
