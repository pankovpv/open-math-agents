import OMAStatements.S_oeis_a267925

open OMA.S_oeis_a267925 PowerSeries Finset

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267925.main := by
  let p (t : ℕ) (i : ℤ) : Bool := decide (-(t : ℤ) ≤ i ∧ i ≤ t ∧ ((t : ℤ) - i) % 4 ≠ 3)
  have cellP : ∀ t i, cell 246 t i = p t i := fun t => by
    induction t with
    | zero => intro i; show decide (i = 0) = p 0 i; apply decide_eq_decide.mpr; omega
    | succ k ih =>
      intro i; show ruleOut 246 (cell 246 k (i - 1)) (cell 246 k i) (cell 246 k (i + 1)) = p (k + 1) i
      rw [ih, ih, ih]; unfold ruleOut
      generalize hl : p k (i - 1) = l; generalize hc : p k i = c; generalize hr : p k (i + 1) = r
      cases l <;> cases c <;> cases r <;>
        simp only [p, decide_eq_true_eq, decide_eq_false_iff_not, Bool.toNat_true, Bool.toNat_false, Nat.testBit_eq_decide_div_mod_eq] at hl hc hr ⊢ <;>
        norm_num <;> push_cast <;> omega
  have step (n : ℕ) : a (n + 2) = 10000 * a n + 111 := by
    unfold a; rw [show 2 * (n + 2) + 1 = (2 * n + 1) + 4 by ring, sum_range_add, mul_sum]; congr 1
    · refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj; rw [cellP, cellP]
      have e : p (n + 2) ((j : ℤ) - ((n + 2 : ℕ) : ℤ)) = p n ((j : ℤ) - (n : ℤ)) := by
        apply decide_eq_decide.mpr; push_cast; omega
      rw [e, show 2 * (n + 2) - j = (2 * n - j) + 4 by omega, pow_add]; split_ifs <;> ring
    · have hv : ∀ x ∈ range 4, (if cell 246 (n + 2) (((2 * n + 1 + x : ℕ) : ℤ) - ((n + 2 : ℕ) : ℤ)) then (10 : ℤ) ^ (2 * (n + 2) - (2 * n + 1 + x)) else 0) =
          if x = 0 then 0 else (10 : ℤ) ^ (3 - x) := fun x hx => by
        have := mem_range.mp hx; rw [cellP]
        have e : p (n + 2) (((2 * n + 1 + x : ℕ) : ℤ) - ((n + 2 : ℕ) : ℤ)) = decide (x ≠ 0) := by
          apply decide_eq_decide.mpr; push_cast; omega
        rw [e, show 2 * (n + 2) - (2 * n + 1 + x) = 3 - x by omega]; by_cases h0 : x = 0 <;> simp [h0]
      rw [sum_congr rfl hv]; decide
  have recQ (m : ℕ) : (a (m + 3) : ℚ) = a (m + 2) + 10000 * a (m + 1) - 10000 * a m := by
    have h1 := step (m + 1); rw [show m + 1 + 2 = m + 3 by ring] at h1; rw [h1, step m]; push_cast; ring
  refine ⟨fun n hn => by obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩; simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]; linarith [recQ m], ?_⟩
  have ct (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) : coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
    rw [← mul_assoc, mul_comm (mk f) (C c), mul_assoc, coeff_C_mul, coeff_mul_X_pow']; split_ifs <;> simp [coeff_mk]
  rw [show ((1 - X) * (1 - 100 * X) * (1 + 100 * X) : ℚ⟦X⟧) = C 1 * X ^ 0 + C (-1) * X ^ 1 + C (-10000) * X ^ 2 + C 10000 * X ^ 3 by simp only [map_one, map_ofNat, map_neg]; ring,
    show (1 + 110 * X : ℚ⟦X⟧) = C 1 * X ^ 0 + C 110 * X ^ 1 by simp only [map_one, map_ofNat]; ring]
  ext n; simp only [mul_add, map_add, ct, coeff_C_mul_X_pow]
  have a0 : a 0 = 1 := by decide
  have a1 : a 1 = 111 := by decide
  have e0 : (a 0 : ℚ) = 1 := by rw [a0]; norm_num
  have e1 : (a 1 : ℚ) = 111 := by rw [a1]; norm_num
  have e2 : (a 2 : ℚ) = 10111 := by rw [step 0, a0]; norm_num
  rcases n with _ | _ | _ | n
  · norm_num [e0]
  · norm_num [e0, e1]
  · norm_num [e0, e1, e2]
  · have := recQ n; simp [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega, show n + 3 - 3 = n by omega]; linarith
