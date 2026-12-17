import OMAStatements.S_oeis_a285076
import Mathlib

open OMA.S_oeis_a285076

private def sq2 (w : List ℕ) : List ℕ := (w.flatMap morph).flatMap morph
private def z : List ℕ := [0, 1, 0, 1, 0, 0, 1, 0, 1, 0]

private lemma ilen (k : ℕ) : 2 ^ k ≤ (iter k).length := by
  have fl (w : List ℕ) : 2 * w.length ≤ (w.flatMap morph).length := by
    induction w with
    | nil => simp
    | cons c w ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have : 2 ≤ (morph c).length := by cases c <;> simp [morph]
      omega
  induction k with
  | zero => simp [iter]
  | succ k ih => rw [iter, pow_succ]; have := fl (iter k); omega

private lemma key (k : ℕ) (hk : 1 ≤ k) : ∃ v w : List ℕ, iter (2 * k) = [0, 1] ++ v ∧ iter (2 * k + 1) = [1, 0] ++ v ++ w := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨[0, 1, 0], [1, 0, 0, 1, 0, 1, 0], by decide, by decide⟩
  | succ k hk ih =>
    obtain ⟨v, w, h1, h2⟩ := ih
    have s01 : sq2 [0, 1] = [0, 1] ++ z := by decide
    have s10 : sq2 [1, 0] = [1, 0] ++ z := by decide
    have sa (u t : List ℕ) : sq2 (u ++ t) = sq2 u ++ sq2 t := by simp [sq2, List.flatMap_append]
    refine ⟨z ++ sq2 v, sq2 w, ?_, ?_⟩
    · rw [show 2 * (k + 1) = 2 * k + 2 by ring]; change sq2 (iter (2 * k)) = _
      rw [h1, sa, s01, List.append_assoc]
    · rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring]; change sq2 (iter (2 * k + 1)) = _
      rw [h2, sa, sa, s10]; simp only [List.append_assoc]

theorem OMA.solution : type_of% @OMA.S_oeis_a285076.main := fun n hn => by
  obtain ⟨v, w, h1, h2⟩ := key n (by omega)
  have hlen : 2 ^ (2 * n) ≤ 2 + v.length := by have := ilen (2 * n); rw [h1, List.length_append] at this; simpa [Nat.add_comm] using this
  have := Nat.lt_two_pow_self (n := n)
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show n ≤ 2 * n by omega)
  unfold a A285073
  rw [h1, h2, show n - 1 = n - 3 + 2 by omega]
  simp only [List.cons_append, List.nil_append, List.getD_cons_succ]
  rw [List.getD_append _ _ _ _ (by omega)]
