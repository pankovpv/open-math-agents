import OMAStatements.S_oeis_a081673

/-! We use @eliayousf's central-trinomial certificate from PR #29614. -/

open OMA.S_oeis_a081673 Finset

private def q0 (n j : ℕ) : ℤ := (n.choose (2 * j) : ℤ) * ((2 * j).choose j : ℤ)
private def q1 (n : ℕ) : ℤ := ∑ j ∈ range (n / 2 + 1), q0 n j

private lemma q2 {n j : ℕ} (h : n < 2 * j) : q0 n j = 0 := by
  simp [q0, Nat.choose_eq_zero_of_lt h]

private lemma q3 {n m : ℕ} (h : n < m) : q1 n = ∑ j ∈ range m, q0 n j :=
  sum_subset (range_mono (by omega)) fun _ _ hj => q2 (by simp at hj; omega)

private lemma q5 (n j : ℕ) :
    ((n : ℤ) + 1) * q0 n j = ((n : ℤ) + 1 - 2 * j) * q0 (n + 1) j := by
  by_cases h : 2 * j ≤ n + 1
  · have hh : (n.choose (2 * j) : ℤ) * (n + 1) =
        ((n + 1).choose (2 * j) : ℤ) * ((n + 1 - 2 * j : ℕ) : ℤ) := by
      exact_mod_cast Nat.choose_mul_succ_eq n (2 * j)
    push_cast [Nat.cast_sub h] at hh
    unfold q0; linear_combination ((2 * j).choose j : ℤ) * hh
  · rw [q2 (by omega), q2 (by omega)]; simp

private lemma q7 (n j : ℕ) :
    ((n : ℤ) + 2) * (n + 1) * q0 n j = ((j : ℤ) + 1) ^ 2 * q0 (n + 2) (j + 1) := by
  have h : ∀ a b : ℕ, ((a : ℤ) + 1) * a.choose b = (a + 1).choose (b + 1) * ((b : ℤ) + 1) :=
    fun a b => by exact_mod_cast Nat.add_one_mul_choose_eq a b
  have h1 := h n (2 * j)
  have h2 := h (n + 1) (2 * j + 1)
  have h3 := h (2 * j) j
  rw [Nat.choose_symm_half] at h3
  have h4 := h (2 * j + 1) j
  push_cast at h1 h2 h3 h4
  unfold q0; rw [show 2 * (j + 1) = 2 * j + 2 by omega]
  linear_combination ((2 * j).choose j : ℤ) * (((n : ℤ) + 2) * h1 + (2 * (j : ℤ) + 1) * h2) +
    ((n + 2).choose (2 * j + 2) : ℤ) * ((2 * (j : ℤ) + 2) * h3 + ((j : ℤ) + 1) * h4)

private lemma q9 (n : ℕ) :
    ((n : ℤ) + 2) * q1 (n + 2) - (2 * ((n : ℤ) + 2) - 1) * q1 (n + 1) -
      3 * ((n : ℤ) + 1) * q1 n = 0 := by
  apply mul_left_cancel₀ (show (n : ℤ) + 2 ≠ 0 by omega)
  rw [mul_zero]
  let b (j : ℕ) : ℤ := (j : ℤ) ^ 2 * q0 (n + 2) j
  calc
    _ = ∑ j ∈ range (n + 3), ((n : ℤ) + 2) * (((n : ℤ) + 2) * q0 (n + 2) j -
        (2 * ((n : ℤ) + 2) - 1) * q0 (n + 1) j - 3 * ((n : ℤ) + 1) * q0 n j) := by
      simp (disch := omega) only [q3 (m := n + 3), mul_sub, mul_sum, sum_sub_distrib]
    _ = 4 * ∑ j ∈ range (n + 3), (b j - b (j + 1)) := by
      rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
      have h1 := q5 (n + 1) j; push_cast at h1
      dsimp only [b]; push_cast
      linear_combination -((n : ℤ) + 2 + 2 * j) * h1 + ((n : ℤ) + 2) * q5 n j - 4 * q7 n j
    _ = 0 := by rw [sum_range_sub']; simp [b, q2 (by omega : n + 2 < 2 * (n + 3))]

theorem OMA.solution : type_of% @OMA.S_oeis_a081673.main := fun n hn => by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have q4 : ∀ m, a m = 3 ^ m - 1 + q1 m := fun _ => rfl
  simp only [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
    show k + 4 - 3 = k + 1 by omega, show k + 4 - 4 = k by omega, q4,
    Nat.cast_add, Nat.cast_ofNat, pow_add]
  have h1 := q9 (k + 2); have h2 := q9 (k + 1); push_cast at h1 h2
  linear_combination (2 * ((k : ℤ) + 4) - 7) * h1 +
    (26 - 8 * ((k : ℤ) + 4)) * h2 + 3 * (2 * ((k : ℤ) + 4) - 5) * q9 k
