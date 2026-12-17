import OMAStatements.S_oeis_a266072
open PowerSeries OMA.S_oeis_a266072

private lemma cs (n : ℕ) (i : ℤ) : cell (n + 1) i = (!cell n (i - 1) && !cell n i) := by
  have : ∀ l c r, update l c r = (!l && !c) := by decide
  simp only [cell, this]

private lemma cp (k : ℕ) : (∀ i, cell (2 * k) i = decide (i = k)) ∧
    (∀ i, cell (2 * k + 1) i = !(decide (i = k) || decide (i = k + 1))) := by
  induction k with
  | zero =>
    refine ⟨fun i => rfl, fun i => ?_⟩
    rw [cs]; change (!decide (i - 1 = 0) && !decide (i = 0)) = _
    by_cases h1 : i = 0 <;> by_cases h2 : i - 1 = 0 <;> simp [h1, h2] <;> omega
  | succ k ih =>
    have h2 : ∀ i, cell (2 * (k + 1)) i = decide (i = ((k + 1 : ℕ) : ℤ)) := fun i => by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, cs, ih.2, ih.2]
      by_cases a : i = k + 1 <;> simp [a] <;> omega
    refine ⟨h2, fun i => ?_⟩
    rw [cs, h2, h2]; push_cast
    by_cases a : i - 1 = k + 1 <;> by_cases b : i = k + 1 <;> simp [a, b] <;> omega

private lemma ac (n : ℕ) : a n = (n : ℤ) - (-1 : ℤ) ^ n * ((n : ℤ) - 1) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · unfold a
    have h : ∀ j : ℕ, cell (2 * k) ((j : ℤ) - (2 * k : ℕ)) = decide (j = 3 * k) := fun j => by
      rw [(cp k).1]; simp only [decide_eq_decide]; push_cast; omega
    simp only [h, decide_eq_true_eq]
    rw [Finset.sum_ite_eq']; simp [show 3 * k < 2 * (2 * k) + 1 by omega]
  · unfold a
    have h : ∀ j : ℕ, (if cell (2 * k + 1) ((j : ℤ) - (2 * k + 1 : ℕ)) = true then (1 : ℤ) else 0) =
        1 - (if j = 3 * k + 1 then 1 else 0) - (if j = 3 * k + 2 then 1 else 0) := fun j => by
      rw [(cp k).2]; push_cast
      by_cases a : j = 3 * k + 1 <;> by_cases b : j = 3 * k + 2 <;>
        simp [a, b, show ((j : ℤ) - (2 * k + 1) = k) ↔ j = 3 * k + 1 by omega,
          show ((j : ℤ) - (2 * k + 1) = k + 1) ↔ j = 3 * k + 2 by omega] <;> omega
    simp only [h]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp [show 3 * k + 1 < 2 * (2 * k + 1) + 1 by omega, show 3 * k + 2 < 2 * (2 * k + 1) + 1 by omega]
    rw [Odd.neg_one_pow ⟨k, by ring⟩]; push_cast; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a266072.main := by
  refine ⟨ac, fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    simp only [ac, Nat.reduceSubDiff, pow_add]; push_cast; ring_nf
  · rw [show ((-1 + X ^ 2) ^ 2 : ℚ⟦X⟧) = 1 - 2 * X ^ 2 + X ^ 4 by ring]
    ext n
    rcases n with _ | _ | _ | _ | n <;>
      simp [mul_sub, mul_add, ← mul_assoc, coeff_mul_C, ← map_ofNat C, coeff_X, ac, pow_succ]
    all_goals ring
