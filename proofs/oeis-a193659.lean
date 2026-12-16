import OMAStatements.S_oeis_a193659
import Mathlib

open OMA.S_oeis_a193659 Finset

namespace OMA.Helpers

private def S (k : ℕ) : ℤ := ∑ i ∈ range (k + 1), (r (k - i) : ℤ)
private def A (s n : ℕ) : ℤ := ∑ k ∈ range (n + 1), (n.choose k : ℤ) * (r (k + s) : ℤ)

private lemma r_succ (k : ℕ) : (r (k + 1) : ℤ) = ∑ i ∈ range (k + 1), ((k + i + 1 : ℕ) : ℤ) * (r (k - i) : ℤ) := by
  rw [r, Fin.sum_univ_eq_sum_range (fun i => (k + i + 1) * r (k - i)) (k + 1)]; push_cast; rfl

private lemma r_step (k : ℕ) : (r (k + 2) : ℤ) = ((k : ℤ) + 3) * (r (k + 1) : ℤ) + 2 * S k := by
  have h1 := r_succ (k + 1); rw [sum_range_succ'] at h1
  have h2 : ∑ i ∈ range (k + 1), ((k + 1 + (i + 1) + 1 : ℕ) : ℤ) * (r (k + 1 - (i + 1)) : ℤ) = (r (k + 1) : ℤ) + 2 * S k := by
    rw [r_succ k, S, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [Nat.add_sub_add_right]; push_cast; ring
  rw [h2] at h1; simp only [Nat.add_zero, Nat.sub_zero] at h1; push_cast at h1; show (r (k + 1 + 1) : ℤ) = _; rw [h1]; ring

private lemma A_pascal (s n : ℕ) : A s (n + 1) = A (s + 1) n + A s n := by
  have h1 : A s (n + 1) = (∑ k ∈ range (n + 1), ((n + 1).choose (k + 1) : ℤ) * (r (k + 1 + s) : ℤ)) + r s := by
    unfold A; rw [sum_range_succ']; simp
  have h2 : A s n = (∑ k ∈ range (n + 1), (n.choose (k + 1) : ℤ) * (r (k + 1 + s) : ℤ)) + r s := by
    unfold A; rw [sum_range_succ', sum_range_succ]; simp
  have h4 : A (s + 1) n = ∑ k ∈ range (n + 1), (n.choose k : ℤ) * (r (k + 1 + s) : ℤ) :=
    sum_congr rfl fun k _ => by rw [show k + (s + 1) = k + 1 + s by omega]
  rw [h1, h2, h4, ← add_assoc, ← sum_add_distrib]; congr 1
  exact sum_congr rfl fun k _ => by rw [Nat.choose_succ_succ']; push_cast; ring

private lemma A_weight (s n : ℕ) :
    ∑ k ∈ range (n + 2), ((n + 1).choose k : ℤ) * k * r (k + s) = ((n : ℤ) + 1) * A (s + 1) n := by
  rw [sum_range_succ']; simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  unfold A; rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have h' : (((n + 1).choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) = ((n : ℤ) + 1) * n.choose k := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
  rw [show k + (s + 1) = k + 1 + s by omega]; push_cast; linear_combination (r (k + 1 + s) : ℤ) * h'

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a193659.main := by
  have r_rec (k : ℕ) : (r (k + 3) : ℤ) = ((k : ℤ) + 5) * r (k + 2) - ((k : ℤ) + 1) * r (k + 1) := by
    have h1 := r_step (k + 1)
    have h2 : S (k + 1) = (r (k + 1) : ℤ) + S k := by unfold S; rw [sum_range_succ']; simp only [Nat.add_sub_add_right, Nat.sub_zero]; ring
    have h3 := r_step k
    rw [h2] at h1; push_cast at h1; linear_combination h1 - h3
  have a_eq (n : ℕ) : (a n : ℤ) = A 0 n := by
    unfold a A; push_cast; rw [← sum_range_reflect (fun k => (n.choose k : ℤ) * r (k + 0))]
    exact sum_congr rfl fun k hk => by simp only [Nat.add_sub_cancel, Nat.add_zero]; rw [Nat.choose_symm (Nat.lt_succ_iff.mp (mem_range.mp hk))]
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have hrel : A 3 (m + 1) = 5 * A 2 (m + 1) - A 1 (m + 1) + ((m : ℤ) + 1) * A 3 m - ((m : ℤ) + 1) * A 2 m := by
    rw [← A_weight 2 m, ← A_weight 1 m]; unfold A
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by rw [r_rec k]; ring
  simp only [Nat.reduceSubDiff, add_tsub_cancel_right, a_eq]; push_cast
  linear_combination hrel + A_pascal 2 (m + 1) - ((m : ℤ) + 1) * A_pascal 2 m + A_pascal 1 (m + 2) - ((m : ℤ) + 7) * A_pascal 1 (m + 1)
    + 2 * ((m : ℤ) + 1) * A_pascal 1 m + A_pascal 0 (m + 3) - ((m : ℤ) + 8) * A_pascal 0 (m + 2) + (3 * (m : ℤ) + 10) * A_pascal 0 (m + 1)
    - 2 * ((m : ℤ) + 1) * A_pascal 0 m
