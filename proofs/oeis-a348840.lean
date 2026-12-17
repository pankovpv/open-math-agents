import OMAStatements.S_oeis_a348840
import Mathlib

open OMA.S_oeis_a348840

private lemma ws (h k : ℕ) : walks (h + 1) k 0 = walks h k 0 + walks h k 1 := by cases k <;> simp [walks]
private lemma wu (h k y : ℕ) : walks h (k + 1) (y + 1) = walks h k y + walks h k (y + 1) + walks h k (y + 2) := by cases h <;> simp [walks]

private lemma l00 (h : ℕ) : walks (h + 1) 0 0 = 1 := by
  induction h with
  | zero => rw [ws]; simp [walks]
  | succ h ih => rw [ws, ih]; simp [walks]

private lemma l11 (h : ℕ) : walks h 1 1 = 1 := by rw [wu h 0 0]; cases h <;> simp [walks, l00]
private lemma l12 (h : ℕ) : walks h 1 2 = if h = 0 then 1 else 0 := by rw [wu h 0 1]; cases h <;> simp [walks]
private lemma l10 (h : ℕ) : walks h 1 0 = h := by induction h <;> simp_all [ws, walks, l11]
private lemma l21 (h : ℕ) : walks h 2 1 = h + 1 + if h = 0 then 1 else 0 := by rw [wu h 1 0, l10, l11, l12]
private lemma l22 (h : ℕ) : walks h 2 2 = 1 + if h = 0 then 1 else 0 := by
  rw [wu h 1 1, l11, l12, wu h 0 2]; cases h <;> simp [walks]

private lemma l20 (h : ℕ) : 2 * walks (h + 1) 2 0 = (h + 1) ^ 2 + (h + 1) + 2 := by
  induction h with
  | zero => rw [ws, l21]; simp [walks]
  | succ h ih => rw [ws (h + 1), l21]; simp only [Nat.succ_ne_zero, if_false, add_zero]; nlinarith

private lemma l30 (h : ℕ) : 6 * walks (h + 1) 3 0 = (h + 1) ^ 3 + 3 * (h + 1) ^ 2 + 14 * (h + 1) + 6 := by
  induction h with
  | zero => rw [ws, wu 0 2 0, l21, l22]; norm_num [walks]
  | succ h ih =>
    have h31 : 2 * walks (h + 1) 3 1 = (h + 1) ^ 2 + 3 * (h + 1) + 6 := by
      rw [wu (h + 1) 2 0, l21, l22]; simp only [Nat.succ_ne_zero, if_false, add_zero]; nlinarith [l20 h]
    rw [ws (h + 1)]; nlinarith

theorem OMA.solution : type_of% @OMA.S_oeis_a348840.main := by
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [T, if_pos (by omega), show m + 3 - 1 - (m + 3 - 2) = 1 by omega, l10]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [T, if_pos (by omega), show m + 4 - 1 - (m + 4 - 3) = 2 by omega, show m + 4 - 3 = m + 1 by omega]
    have h3 : 2 * walks (m + 1) 2 0 = (m + 1) * (m + 1 + 1) + 2 := by rw [l20]; ring
    generalize (m + 1) * (m + 1 + 1) = x at h3 ⊢; omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    rw [T, if_pos (by omega), show m + 5 - 1 - (m + 5 - 4) = 3 by omega, show m + 5 - 4 = m + 1 by omega]
    have hq : (6 : ℚ) * (walks (m + 1) 3 0 : ℚ) = ((m : ℚ) + 1) ^ 3 + 3 * ((m : ℚ) + 1) ^ 2 + 14 * ((m : ℚ) + 1) + 6 := by
      exact_mod_cast l30 m
    push_cast; linear_combination (1 / 6 : ℚ) * hq
