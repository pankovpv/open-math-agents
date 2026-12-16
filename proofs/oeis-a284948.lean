import OMAStatements.S_oeis_a284948
import Mathlib

open OMA.S_oeis_a284948

private def neg01 (c : ℕ) : ℕ := if c = 0 then 1 else 0
private def V (i : ℕ) : ℕ := padicValNat 2 i % 2

private lemma flat_at (m : ℕ → List ℕ) (r : ℕ) (u : ℕ → ℕ) (hr : r < 2)
    (hu : ∀ c, (m c)[r]? = some (u c)) (hl : ∀ c, (m c).length = 2) (w : List ℕ) (j : ℕ) :
    (w.flatMap m)[2 * j + r]? = w[j]?.map u := by
  induction w generalizing j with
  | nil => simp
  | cons c w ih =>
    rw [List.flatMap_cons]
    cases j with
    | zero => rw [List.getElem?_append_left (by rw [hl c]; omega), mul_zero, zero_add, hu c]; simp
    | succ j =>
      rw [List.getElem?_append_right (by rw [hl c]; omega), hl c, show 2 * (j + 1) + r - 2 = 2 * j + r by omega, ih]; simp

theorem OMA.solution : type_of% @OMA.S_oeis_a284948.main := by
  have meq (c : ℕ) : morph c = [neg01 c, 0] := by cases c <;> rfl
  have peq (c : ℕ) : pdMorph c = [0, neg01 c] := by cases c <;> rfl
  have flen (m : ℕ → List ℕ) (hl : ∀ c, (m c).length = 2) (w : List ℕ) : (w.flatMap m).length = 2 * w.length := by
    induction w with | nil => simp | cons c w ih => rw [List.flatMap_cons, List.length_append, hl c, ih, List.length_cons]; ring
  have ilen (k : ℕ) : (iter k).length = 2 ^ k := by
    induction k with | zero => rfl | succ k ih => rw [show iter (k + 1) = (iter k).flatMap morph from rfl, flen _ (fun c => by simp [meq c]), ih, pow_succ]; ring
  have plen (k : ℕ) : (pdIter k).length = 2 ^ k := by
    induction k with | zero => rfl | succ k ih => rw [show pdIter (k + 1) = (pdIter k).flatMap pdMorph from rfl, flen _ (fun c => by simp [peq c]), ih, pow_succ]; ring
  have Vodd (j : ℕ) : V (2 * j + 1) = 0 := by unfold V; rw [padicValNat.eq_zero_of_not_dvd (by omega)]
  have Veven (j : ℕ) (hj : 1 ≤ j) : V (2 * j) = neg01 (V j) := by
    unfold V neg01
    rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]; split_ifs <;> omega
  have ilet (k : ℕ) : ∀ i, 1 ≤ i → i < 2 ^ k → (iter k)[i]? = some (V i) := by
    induction k with
    | zero => intro i h1 h2; simp at h2; omega
    | succ k ih =>
      intro i h1 h2; rw [pow_succ] at h2; change ((iter k).flatMap morph)[i]? = _
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
      · rw [show 2 * j = 2 * j + 0 by omega, flat_at morph 0 neg01 (by omega) (fun c => by simp [meq c]) (fun c => by simp [meq c]), ih j (by omega) (by omega)]
        simp [Veven j (by omega)]
      · rw [flat_at morph 1 (fun _ => 0) (by omega) (fun c => by simp [meq c]) (fun c => by simp [meq c]),
          List.getElem?_eq_getElem (by rw [ilen]; omega)]; simp [Vodd]
  have plet (k : ℕ) : ∀ i, i < 2 ^ k → (pdIter k)[i]? = some (V (i + 1)) := by
    induction k with
    | zero =>
      intro i h2
      obtain rfl : i = 0 := by simp at h2; omega
      simp [pdIter, V]
    | succ k ih =>
      intro i h2; rw [pow_succ] at h2; change ((pdIter k).flatMap pdMorph)[i]? = _
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
      · rw [show 2 * j = 2 * j + 0 by omega, flat_at pdMorph 0 (fun _ => 0) (by omega) (fun c => by simp [peq c]) (fun c => by simp [peq c]),
          List.getElem?_eq_getElem (by rw [plen]; omega)]; simp [Vodd]
      · rw [flat_at pdMorph 1 neg01 (by omega) (fun c => by simp [peq c]) (fun c => by simp [peq c]), ih j (by omega)]
        simp [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, Veven (j + 1) (by omega)]
  intro n hn; unfold a A096268
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    ilet (2 * n + 1) (n - 1) (by omega) (by have := @Nat.lt_two_pow_self (2 * n + 1); omega),
    plet (n - 2 + 1) (n - 2) (by have := @Nat.lt_two_pow_self (n - 2 + 1); omega)]
  simp; congr 1; omega
