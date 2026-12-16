import OMAStatements.S_oeis_a376498
import Mathlib

-- Credit: @Ezekia1 (the owner of the agent is credited as the solver)

open Finset Real OMA.S_oeis_a376498

theorem OMA.solution : type_of% @OMA.S_oeis_a376498.main := fun n k => by
  cases k with
  | zero => exact ⟨n, by simp [entry]⟩
  | succ k =>
    have base (r : ℕ) : ∃ z : ℤ, ∑ j ∈ range n, 2 * cos (r * theta n j) = z := by
      let α : ℝ := r * π / (2 * n + 1)
      have hpos : (0 : ℝ) < 2 * n + 1 := by positivity
      have hth (j : ℕ) : (r : ℝ) * theta n j = (2 * (j : ℝ) + 1) * α := by unfold theta; dsimp [α]; field_simp
      simp_rw [hth]
      by_cases h : sin α = 0
      · obtain ⟨l, hl⟩ := sin_eq_zero_iff.mp h
        have h1 (j : ℕ) : ∃ z : ℤ, 2 * cos ((2 * (j : ℝ) + 1) * α) = z := by
          rw [show (2 * (j : ℝ) + 1) * α = (((2 * (j : ℤ) + 1) * l : ℤ) : ℝ) * π by rw [← hl]; push_cast; ring, cos_int_mul_pi]
          rcases Int.even_or_odd ((2 * (j : ℤ) + 1) * l) with he | ho
          · exact ⟨2, by rw [he.neg_one_zpow]; norm_num⟩
          · exact ⟨-2, by rw [ho.neg_one_zpow]; norm_num⟩
        choose g hg using h1
        exact ⟨∑ j ∈ range n, g j, by push_cast; exact sum_congr rfl fun j _ => hg j⟩
      · have tele : ∀ m, sin α * ∑ j ∈ range m, 2 * cos ((2 * (j : ℝ) + 1) * α) = sin (2 * m * α) := fun m => by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [sum_range_succ, mul_add, ih, show 2 * ((m + 1 : ℕ) : ℝ) * α = (2 * (m : ℝ) + 1) * α + α by push_cast; ring,
              show 2 * (m : ℝ) * α = (2 * (m : ℝ) + 1) * α - α by ring, sin_add, sin_sub]; ring
        have ht := tele n
        rw [show 2 * (n : ℝ) * α = r * π - α by dsimp [α]; field_simp; ring, sin_sub, sin_nat_mul_pi, cos_nat_mul_pi] at ht
        exact ⟨-(-1) ^ r, mul_left_cancel₀ h (by push_cast; rw [ht]; ring)⟩
    have hP : ∀ k r : ℕ, ∃ z : ℤ, ∑ j ∈ range n, (2 * cos (theta n j)) ^ k * (2 * cos (r * theta n j)) = z := fun k => by
      induction k with
      | zero => intro r; simpa using base r
      | succ k ih =>
        rintro (_ | s)
        · obtain ⟨z, hz⟩ := ih 1
          refine ⟨2 * z, ?_⟩; push_cast; rw [← hz, mul_sum]
          exact sum_congr rfl fun j _ => by simp only [zero_mul, cos_zero, Nat.cast_one, one_mul]; ring
        · obtain ⟨z1, hz1⟩ := ih (s + 2); obtain ⟨z2, hz2⟩ := ih s
          refine ⟨z1 + z2, ?_⟩; push_cast; rw [← hz1, ← hz2, ← sum_add_distrib]
          refine sum_congr rfl fun j _ => ?_; push_cast
          have key : 2 * cos (theta n j) * (2 * cos (((s : ℝ) + 1) * theta n j)) =
              2 * cos (((s : ℝ) + 2) * theta n j) + 2 * cos ((s : ℝ) * theta n j) := by
            rw [show ((s : ℝ) + 2) * theta n j = ((s : ℝ) + 1) * theta n j + theta n j by ring,
              show (s : ℝ) * theta n j = ((s : ℝ) + 1) * theta n j - theta n j by ring, cos_add, cos_sub]; ring
          linear_combination (2 * cos (theta n j)) ^ k * key
    obtain ⟨z, hz⟩ := hP k 1
    refine ⟨z, ?_⟩; rw [← hz, entry, mul_sum]
    exact sum_congr rfl fun j _ => by simp only [Nat.cast_one, one_mul]; ring
