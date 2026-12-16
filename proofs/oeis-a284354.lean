import OMAStatements.S_oeis_a284354

open OMA.S_oeis_a284354 PowerSeries

private def tick (f : ℤ → ℤ → Bool) (x y : ℤ) :=
  Nat.testBit 899 ((f x y).toNat + 2 * ((f (x - 1) y).toNat + (f (x + 1) y).toNat + (f x (y - 1)).toNat + (f x (y + 1)).toNat))
private def oddS (x y : ℤ) := decide (¬ ((x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (y = 0 ∧ (x = 1 ∨ x = -1))))
private def evenS (x y : ℤ) := decide (¬ ((x = 1 ∨ x = -1) ∧ (y = 1 ∨ y = -1)))

private lemma pat (m : ℕ) : state (2 * m + 1) = oddS ∧ state (2 * m + 2) = evenS := by
  have cyc : tick (state 0) = oddS ∧ tick oddS = evenS ∧ tick evenS = oddS := by
    refine ⟨?_, ?_, ?_⟩ <;> funext x y
    all_goals
      simp only [tick, state, oddS, evenS, Bool.toNat, Bool.cond_eq_ite, decide_eq_true_eq]
      split_ifs <;> (first | apply true_eq_decide_iff.mpr | apply false_eq_decide_iff.mpr) <;> omega
  have st {t : ℕ} {f : ℤ → ℤ → Bool} (h : state t = f) : state (t + 1) = tick f := congrArg tick h
  induction m with
  | zero => exact ⟨cyc.1, (st (t := 1) cyc.1).trans cyc.2.1⟩
  | succ m ih => have h := (st ih.2).trans cyc.2.2; exact ⟨h, (st h).trans cyc.2.1⟩

private lemma geom (n : ℕ) : (∑ j ∈ Finset.range n, 2 ^ (n - 1 - j)) + 1 = 2 ^ n := by
  rw [Finset.sum_range_reflect (fun j => 2 ^ j), Nat.geomSum_eq (by decide)]
  simp only [Nat.reduceSub, Nat.div_one]; have := Nat.one_le_two_pow (n := n); omega

private lemma ev (n : ℕ) (h : n % 2 = 0) : 4 * (a n : ℤ) = 2 ^ (n + 3) - 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 2 := ⟨n / 2 - 1, by omega⟩
  have E : (a (2 * m + 2) : ℤ) + 1 = 2 ^ (2 * m + 2 + 1) := by
    exact_mod_cast (by simpa [a, (pat m).2, evenS] using geom (2 * m + 2 + 1) : a (2 * m + 2) + 1 = 2 ^ (2 * m + 2 + 1))
  change 4 * (a (2 * m + 2) : ℤ) = 2 ^ (2 * m + 2 + 1 + 2) - 4; rw [pow_add]; linear_combination 4 * E

private lemma od (n : ℕ) (h : n % 2 = 1) : 4 * (a n : ℤ) = 3 * 2 ^ (n + 1) - 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  let k := 2 * m
  have H : a (k + 1) + 1 = 3 * 2 ^ k := by
    unfold a; rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have on (x : ℕ) : (x : ℤ) + 1 ≠ 0 ∧ (x : ℤ) + 1 + 1 ≠ -1 := by omega
    simp [k, (pat m).1, oddS, Nat.add_sub_add_right, pow_succ, on]
    have := geom k; simp [k, Nat.sub_sub, Nat.add_comm 1] at this; omega
  have E : (a (k + 1) : ℤ) + 1 = 3 * 2 ^ k := by exact_mod_cast H
  change 4 * (a (k + 1) : ℤ) = 3 * 2 ^ (k + 2) - 4; rw [pow_add]; linear_combination 4 * E

private lemma hrec (n : ℕ) (hn : 2 < n) : (a n : ℤ) = a (n - 1) + 4 * a (n - 2) - 4 * a (n - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  change (a (k + 3) : ℤ) = a (k + 2) + 4 * a (k + 1) - 4 * a k
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have := ev k h; have := od (k + 1) (by omega); have := ev (k + 2) (by omega); have := od (k + 3) (by omega)
    simp only [pow_add] at *; linarith
  · have := od k h; have := ev (k + 1) (by omega); have := od (k + 2) (by omega); have := ev (k + 3) (by omega)
    simp only [pow_add] at *; linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a284354.main := by
  refine ⟨?_, ev, od, hrec⟩
  set A : ℤ⟦X⟧ := mk (fun n => (a n : ℤ)) with hA
  rw [show A * ((1 - X) * (1 - 2 * X) * (1 + 2 * X)) = A - A * X ^ 1 - C 4 * (A * X ^ 2) + C 4 * (A * X ^ 3) by rw [map_ofNat C 4]; ring,
    show (1 + X + X ^ 2 : ℤ⟦X⟧) = 1 + X ^ 1 + X ^ 2 by ring]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', hA, coeff_mk, coeff_one, coeff_X_pow]
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n <;> decide
  · have r := hrec n (by omega)
    simp (disch := omega) [if_pos, if_neg]
    linear_combination r
