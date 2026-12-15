import OMAStatements.S_oeis_a266615
import Mathlib

open OMA.S_oeis_a266615 Finset PowerSeries

namespace A266615Aux

def p (t : ℕ) (i : ℤ) : Bool :=
  decide ((t % 4 = 0 ∧ i = t) ∨ (t % 4 = 1 ∧ ¬((t : ℤ) - 2 ≤ i ∧ i ≤ t)) ∨
    (t % 4 = 2 ∧ (i = (t : ℤ) - 2 ∨ i = t)) ∨ (t % 4 = 3 ∧ (i = (t : ℤ) - 2 ∨ i < (t : ℤ) - 4 ∨ (t : ℤ) < i)))

set_option maxHeartbeats 4000000 in
lemma tr (t : ℕ) (i : ℤ) (l c r : Bool) (hl : p t (i - 1) = l) (hc : p t i = c) (hr : p t (i + 1) = r) :
    p (t + 1) i = Nat.testBit 41 (4 * l.toNat + 2 * c.toNat + r.toNat) := by
  cases l <;> cases c <;> cases r <;>
    simp only [p, decide_eq_true_eq, decide_eq_false_iff_not, Bool.toNat_true, Bool.toNat_false,
      Nat.testBit_eq_decide_div_mod_eq] at hl hc hr ⊢ <;> norm_num <;> push_cast <;> omega

lemma cellP (t : ℕ) : ∀ i, cell 41 t i = p t i := by
  induction t with
  | zero => intro i; exact decide_eq_decide.mpr (by constructor <;> intro h <;> omega)
  | succ k ih => intro i; show ruleOut 41 _ _ _ = _; rw [ih, ih, ih]; exact (tr k i _ _ _ rfl rfl rfl).symm

lemma on_step (t : ℕ) : onCount 41 (t + 4) = onCount 41 t + if t % 2 = 0 then 0 else 8 := by
  unfold onCount
  rw [show 2 * (t + 4) + 1 = 8 + (2 * t + 1) by ring, sum_range_add]
  have hm : ∀ j ∈ range (2 * t + 1),
      (if cell 41 (t + 4) (((8 + j : ℕ) : ℤ) - ((t + 4 : ℕ) : ℤ)) then 1 else 0) =
      (if cell 41 t ((j : ℤ) - t) then 1 else 0) := fun j hj => by
    rw [cellP, cellP, show p (t + 4) (((8 + j : ℕ) : ℤ) - ((t + 4 : ℕ) : ℤ)) = p t ((j : ℤ) - t) from
      decide_eq_decide.mpr (by have := mem_range.mp hj; push_cast; constructor <;> intro h <;> omega)]
  have hh : ∀ j ∈ range 8,
      (if cell 41 (t + 4) ((j : ℤ) - ((t + 4 : ℕ) : ℤ)) then 1 else 0) = if t % 2 = 0 then 0 else 1 := fun j hj => by
    rw [cellP, show p (t + 4) ((j : ℤ) - ((t + 4 : ℕ) : ℤ)) = decide (t % 2 = 1) from
      decide_eq_decide.mpr (by have := mem_range.mp hj; push_cast; constructor <;> intro h <;> omega)]
    rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h]
  rw [sum_congr rfl hm, sum_congr rfl hh]; rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h] <;> omega

lemma recQ (m : ℕ) : (a (m + 7) : ℚ) = a (m + 6) + a (m + 5) - a (m + 4) + a (m + 3)
    - a (m + 2) - a (m + 1) + a m := by
  have h (k : ℕ) : a (k + 1) = a k + onCount 41 (k + 1) := by simp [a, sum_range_succ]
  have := h (m + 6); have := h (m + 4); have := h (m + 2); have := h m
  have := on_step (m + 3); have := on_step (m + 1)
  simp only [add_assoc, Nat.reduceAdd] at *; norm_cast; split_ifs at * <;> omega

end A266615Aux

open A266615Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a266615.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    simpa [Nat.reduceSubDiff] using recQ m
  rw [show ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2) : ℚ⟦X⟧) =
    1 - X - X ^ 2 + X ^ 3 - X ^ 4 + X ^ 5 + X ^ 6 - X ^ 7 by ring]
  have ha : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 3 ∧ a 3 = 6 ∧ a 4 = 7 ∧ a 5 = 15 ∧ a 6 = 17 := by decide
  ext n
  rcases n with _ | _ | _ | _ | _ | _ | _ | n <;>
    simp [mul_sub, mul_add, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C, ← map_ofNat C, ha, recQ]
  all_goals ring
