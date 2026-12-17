import OMAStatements.S_oeis_a141387
import Mathlib

open OMA.S_oeis_a141387 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a141387.main := fun n k => by
  have sqs (x : ℕ) : ((Real.sqrt (x : ℝ) : ℂ)) * ((Real.sqrt (x : ℝ) : ℂ)) = (x : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp
  have hA : ∑ j, raising n k j * raising n k j = (((n - (k.1 - 1)) * k.1 : ℕ) : ℂ) := by
    unfold raising; rcases Nat.eq_zero_or_pos k.1 with h0 | hp
    · simp [h0]
    · obtain ⟨k', hk'⟩ : ∃ k', k.1 = k' + 1 := ⟨k.1 - 1, by omega⟩
      rw [sum_eq_single (⟨k', by omega⟩ : Fin (n + 1))]
      · simp only [hk', if_true]; rw [sqs]; simp
      · intro b _ hb; simp [show ¬ k.1 = b.1 + 1 from fun h => hb (Fin.ext (by simp; omega))]
      · simp
  have hB : ∑ j, raising n j k * raising n j k = (((n - k.1) * (k.1 + 1) : ℕ) : ℂ) := by
    unfold raising; by_cases hk : k.1 < n
    · rw [sum_eq_single (⟨k.1 + 1, by omega⟩ : Fin (n + 1))]
      · simp only [if_true]; rw [sqs]
      · intro b _ hb; simp [show ¬ b.1 = k.1 + 1 from fun h => hb (Fin.ext (by simp; omega))]
      · simp
    · simp [show n - k.1 = 0 by omega, show ∀ b : Fin (n + 1), ¬ b.1 = k.1 + 1 from fun b => by omega]
  have hC : ∑ j, raising n k j * raising n j k = 0 := sum_eq_zero fun j _ => by
    unfold raising; by_cases h : k.1 = j.1 + 1
    · simp only [show ¬ j.1 = k.1 + 1 by omega, if_false, mul_zero]
    · simp [h]
  have hT : (((n - (k.1 - 1)) * k.1 : ℕ) : ℂ) + (((n - k.1) * (k.1 + 1) : ℕ) : ℂ) = (triangle n k.1 : ℂ) := by
    rw [← Nat.cast_add]; congr 1; unfold triangle; have := k.isLt
    rcases Nat.eq_zero_or_pos k.1 with h0 | hp
    · rw [h0]; simp
    · obtain ⟨k', hk'⟩ : ∃ k', k.1 = k' + 1 := ⟨k.1 - 1, by omega⟩
      obtain ⟨r, rfl⟩ : ∃ r, n = k' + 1 + r := ⟨n - (k' + 1), by omega⟩
      rw [hk', show k' + 1 + r - (k' + 1 - 1) = r + 1 by omega, show k' + 1 + r - (k' + 1) = r by omega]; ring
  constructor
  · simp only [J₁, Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    simp only [show ∀ j, 1 / 2 * (raising n k j + raising n j k) * (1 / 2 * (raising n j k + raising n k j)) =
      (1 / 4 : ℂ) * (raising n k j * raising n k j) + (1 / 4 : ℂ) * (raising n j k * raising n j k) + (1 / 2 : ℂ) * (raising n k j * raising n j k) by intro; ring,
      sum_add_distrib, ← mul_sum, hA, hB, hC]; rw [← hT]; ring
  · simp only [J₂, Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
    simp only [show ∀ j, -Complex.I / 2 * (raising n k j - raising n j k) * (-Complex.I / 2 * (raising n j k - raising n k j)) =
      (1 / 4 : ℂ) * (raising n k j * raising n k j) + (1 / 4 : ℂ) * (raising n j k * raising n j k) + (-1 / 2 : ℂ) * (raising n k j * raising n j k) by
        intro j; linear_combination (1 / 4 : ℂ) * (raising n k j - raising n j k) * (raising n j k - raising n k j) * Complex.I_mul_I,
      sum_add_distrib, ← mul_sum, hA, hB, hC]; rw [← hT]; ring
