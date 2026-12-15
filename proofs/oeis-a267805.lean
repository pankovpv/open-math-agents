import OMAStatements.S_oeis_a267805
import Mathlib

open OMA.S_oeis_a267805 Finset PowerSeries

namespace A267805Aux

def p (t : ℕ) (i : ℤ) : Bool :=
  decide (-(t : ℤ) ≤ i ∧ i ≤ t ∧ ((t % 2 = 0 ∧ ((t : ℤ) - i) % 4 ≠ 3) ∨
    (t % 2 = 1 ∧ (i = t ∨ ((t : ℤ) - i) % 4 = 1 ∨ ((t : ℤ) - i) % 4 = 2))))

lemma tr (t : ℕ) (i : ℤ) (l c r : Bool) (hl : p t (i - 1) = l) (hc : p t i = c) (hr : p t (i + 1) = r) :
    p (t + 1) i = Nat.testBit 214 (4 * l.toNat + 2 * c.toNat + r.toNat) := by
  cases l <;> cases c <;> cases r <;>
    simp only [p, decide_eq_true_eq, decide_eq_false_iff_not, Bool.toNat_true, Bool.toNat_false,
      Nat.testBit_eq_decide_div_mod_eq] at hl hc hr ⊢ <;> norm_num <;> push_cast <;> omega

lemma cellP (t : ℕ) : ∀ i, cell 214 t i = p t i := by
  induction t with
  | zero => intro i; exact decide_eq_decide.mpr (by constructor <;> intro h <;> omega)
  | succ k ih => intro i; show ruleOut 214 _ _ _ = _; rw [ih, ih, ih]; exact (tr k i _ _ _ rfl rfl rfl).symm

def w (n j : ℕ) : ℤ := if cell 214 n ((j : ℤ) - n) then (2 : ℤ) ^ (2 * n - j) else 0

lemma a_step (n : ℕ) (c : ℤ) (f : ℕ → Prop) [DecidablePred f]
    (hf : ∀ x < 5, p (n + 2) (((2 * n + x : ℕ) : ℤ) - ((n + 2 : ℕ) : ℤ)) = decide (f x))
    (hc : ∑ x ∈ range 5, (if f x then (2 : ℤ) ^ (4 - x) else 0) = c + 16) :
    a (n + 2) = 16 * a n + c := by
  have hm : ∑ j ∈ range (2 * n), w (n + 2) j = 16 * ∑ j ∈ range (2 * n), w n j := by
    rw [mul_sum]; refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    simp only [w, cellP, show p (n + 2) ((j : ℤ) - ((n + 2 : ℕ) : ℤ)) = p n ((j : ℤ) - n) from
      decide_eq_decide.mpr (by push_cast; constructor <;> intro h <;> omega),
      show 2 * (n + 2) - j = (2 * n - j) + 4 by omega, pow_add]
    split_ifs <;> ring
  have ht2 : ∑ x ∈ range 5, w (n + 2) (2 * n + x) = ∑ x ∈ range 5, if f x then (2 : ℤ) ^ (4 - x) else 0 :=
    sum_congr rfl fun x hx => by
      simp only [w, cellP, hf x (mem_range.mp hx), show 2 * (n + 2) - (2 * n + x) = 4 - x by omega, decide_eq_true_eq]
  have ht0 : ∑ x ∈ range 1, w n (2 * n + x) = 1 := by
    simp only [sum_range_one, add_zero, w, cellP, p, Nat.sub_self, pow_zero, decide_eq_true_eq]
    rw [if_pos (by push_cast; omega)]
  change ∑ j ∈ range (2 * (n + 2) + 1), w (n + 2) j = 16 * ∑ j ∈ range (2 * n + 1), w n j + c
  rw [show 2 * (n + 2) + 1 = 2 * n + 5 by ring, sum_range_add, sum_range_add, hm, ht2, hc, ht0]; ring

lemma recQ (m : ℕ) : (a (m + 4) : ℚ) = 17 * a (m + 2) - 16 * a m := by
  have he (n : ℕ) (h : n % 2 = 0) : a (n + 2) = 16 * a n + 7 :=
    a_step n 7 (· ≠ 1) (fun x hx => decide_eq_decide.mpr (by push_cast; constructor <;> intro h' <;> omega)) (by decide)
  have ho (n : ℕ) (h : n % 2 = 1) : a (n + 2) = 16 * a n + (-9) :=
    a_step n (-9) (2 ≤ ·) (fun x hx => decide_eq_decide.mpr (by push_cast; constructor <;> intro h' <;> omega)) (by decide)
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · rw [he (m + 2) (by omega), he m h]; push_cast; ring
  · rw [ho (m + 2) (by omega), ho m h]; push_cast; ring

end A267805Aux

open A267805Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a267805.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    simpa using recQ m
  rw [show ((1 - X) * (1 + X) * (1 - 4 * X) * (1 + 4 * X) : ℚ⟦X⟧) = 1 - 17 * X ^ 2 + 16 * X ^ 4 by ring]
  have : a 0 = 1 ∧ a 1 = 7 ∧ a 2 = 23 ∧ a 3 = 103 := by decide
  ext n
  rcases n with _ | _ | _ | _ | n <;>
    simp [mul_sub, mul_add, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C, ← map_ofNat C, this, recQ]
  all_goals ring
