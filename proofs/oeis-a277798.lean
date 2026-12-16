import OMAStatements.S_oeis_a277798

open OMA.S_oeis_a277798 PowerSeries

private lemma cf (n : ℕ) : (a n : ℚ) = (-10 + 89 * (-10 : ℚ) ^ n + 10 * (-1 : ℚ) ^ n + 91 * (10 : ℚ) ^ n) / 180 := by
  have ut (c r l u d : Bool) : (1 : ℕ).testBit (c.toNat + 2 * (r.toNat + l.toNat + u.toNat + d.toNat)) = true ↔
      c = false ∧ r = false ∧ l = false ∧ u = false ∧ d = false := by
    cases c <;> cases r <;> cases l <;> cases u <;> cases d <;> decide
  have se {t : ℕ} (h : ∀ i j : ℤ, cell 1 t i j = decide (i = 0 ∧ j = 0)) (i j : ℤ) :
      cell 1 (t + 1) i j = decide (1 < i.natAbs + j.natAbs) := by
    rw [Bool.eq_iff_iff]; change (1 : ℕ).testBit _ = true ↔ _; rw [ut]; simp only [h, decide_eq_false_iff_not, decide_eq_true_eq]; omega
  have ce : ∀ m (i j : ℤ), cell 1 (2 * m) i j = decide (i = 0 ∧ j = 0) := fun m => by
    induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro i j; rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Bool.eq_iff_iff]
      change (1 : ℕ).testBit _ = true ↔ _; rw [ut]; simp only [se ih, decide_eq_false_iff_not, decide_eq_true_eq]; omega
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have ha : a (2 * m) = (10 : ℤ) ^ (2 * m) := by
      unfold a
      have hc : ∑ k ∈ Finset.range (2 * m + 1), (if cell 1 (2 * m) (k : ℤ) 0 then (10 : ℤ) ^ (2 * m - k) else 0) =
          ∑ k ∈ Finset.range (2 * m + 1), (if k = 0 then (10 : ℤ) ^ (2 * m - k) else 0) :=
        Finset.sum_congr rfl fun k _ => by rw [ce]; simp
      rw [hc, Finset.sum_ite_eq' (Finset.range (2 * m + 1)) 0 (fun k => (10 : ℤ) ^ (2 * m - k))]; simp
    rw [ha]; push_cast; simp only [pow_mul]; norm_num; ring
  · have ha : a (2 * m + 1) = ∑ j ∈ Finset.range (2 * m), (10 : ℤ) ^ j := by
      unfold a
      rw [← Finset.sum_range_reflect (fun k => if cell 1 (2 * m + 1) (k : ℤ) 0 then (10 : ℤ) ^ (2 * m + 1 - k) else 0) (2 * m + 2)]
      simp only [show 2 * m + 2 - 1 = 2 * m + 1 by omega]; rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have co := se (ce m)
      simp [co, show 2 * m + 1 - 2 * m = 1 by omega]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.mp hj; rw [if_pos (by omega)]; congr 1; omega
    have hm : (a (2 * m + 1) : ℚ) * 9 = (10 : ℚ) ^ (2 * m) - 1 := by
      rw [ha]; push_cast; have := geom_sum_mul (10 : ℚ) (2 * m); linarith
    simp only [pow_succ, pow_mul] at hm ⊢; norm_num at hm ⊢; linarith

private lemma hrec (n : ℕ) (hn : 4 ≤ n) : (a n : ℚ) = 101 * a (n - 2) - 100 * a (n - 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  simp only [show k + 4 - 2 = k + 2 by omega, show k + 4 - 4 = k by omega, cf]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a277798.main := by
  refine ⟨?_, hrec, cf⟩
  let s := mk fun n => (a n : ℚ)
  rw [show s * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) : ℚ⟦X⟧) = C 1 * (s * X ^ 0) + C (-101) * (s * X ^ 2) + C 100 * (s * X ^ 4) by
        simp only [map_neg, map_one, map_ofNat]; ring,
    show (1 - X ^ 2 + 11 * X ^ 3 : ℚ⟦X⟧) = C 1 * X ^ 0 + C (-1) * X ^ 2 + C 11 * X ^ 3 by
        simp only [map_neg, map_one, map_ofNat]; ring]
  ext n
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, s, coeff_mk]
  by_cases hn : n < 4
  · interval_cases n <;> norm_num [cf]
  · have hr := hrec n (by omega)
    simp (disch := omega) [if_pos, if_neg]; linarith
