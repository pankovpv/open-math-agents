import OMAStatements.S_oeis_a230001

open OMA.S_oeis_a230001 Polynomial

private def ar : List ℕ → List ℕ → List ℕ
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => (x + y) :: ar a b

private def rs : ℕ → List ℕ × List ℕ
  | 0 => ([1], [1])
  | n + 1 => let (a, b) := rs n; (b, ar b (List.replicate (2 * n + 3) 0 ++ a))

private def cr (d : ℕ) : ℕ → List ℕ → Bool
  | i, [] => decide (d < i + 49)
  | i, x :: xs => decide (x ≠ 21 ∧ (49 ≤ i → i + 49 ≤ d → 22 ≤ x) ∧ (d < i → x = 0)) && cr d (i + 1) xs

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem baseCalc : (cr 1378 0 (rs 52).1 && cr 1430 0 (rs 52).2) = true := by decide +kernel

private def gd (n d : ℕ) : Prop :=
  ∀ i, let x := (v n).coeff i; x ≠ 21 ∧ (49 ≤ i → i + 49 ≤ d → 22 ≤ x) ∧ (d < i → x = 0)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a230001.main) := by
  have har : ∀ a b i, (ar a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
    intro a; induction a with
    | nil => simp [ar]
    | cons x a ih =>
      rintro (_ | ⟨y, b⟩) (_ | i)
      · simp [ar]
      · simp [ar]
      · rfl
      · exact ih b i
  have hrc : ∀ n, (∀ i, (rs n).1.getD i 0 = (v n).coeff i) ∧ (∀ i, (rs n).2.getD i 0 = (v (n + 1)).coeff i) := by
    intro n; induction n with
    | zero => exact ⟨fun i => by cases i <;> simp [rs, v, coeff_one], fun i => by cases i <;> simp [rs, v, coeff_one]⟩
    | succ n ih =>
      refine ⟨ih.2, fun i => ?_⟩
      change (ar (rs n).2 (List.replicate (2 * n + 3) 0 ++ (rs n).1)).getD i 0 = _
      rw [har, ih.2, v, coeff_add, coeff_X_pow_mul']
      split_ifs with h
      · rw [List.getD_append_right]
        · simp only [List.length_replicate, ih.1]
        · simpa using h
      · rw [List.getD_append]
        · simp [List.getD_eq_getElem?_getD]
        · simpa using Nat.lt_of_not_ge h
  have hcs : ∀ d i xs, cr d i xs = true →
      ∀ j, let x := xs.getD j 0; x ≠ 21 ∧ (49 ≤ i + j → i + j + 49 ≤ d → 22 ≤ x) ∧ (d < i + j → x = 0) := by
    intro d i xs; induction xs generalizing i with
    | nil => simp [cr]; intro h j; omega
    | cons x xs ih =>
      simp only [cr, Bool.and_eq_true, decide_eq_true_eq]
      rintro ⟨h1, h2⟩ (_ | j)
      · simpa using h1
      · change let y := xs.getD j 0; y ≠ 21 ∧ (49 ≤ i + (j + 1) → i + (j + 1) + 49 ≤ d → 22 ≤ y) ∧ (d < i + (j + 1) → y = 0)
        simpa only [show i + (j + 1) = i + 1 + j by omega] using ih (i + 1) h2 j
  have hbg : gd 52 1378 ∧ gd 53 1430 := by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp baseCalc
    exact ⟨fun i => by simpa only [Nat.zero_add, (hrc 52).1] using hcs _ _ _ ha i,
           fun i => by simpa only [Nat.zero_add, (hrc 52).2] using hcs _ _ _ hb i⟩
  have hev : ∀ t, ∃ d e, gd (52 + t) d ∧ gd (52 + t + 1) e ∧
      2 * (52 + t) + 101 ≤ e ∧ d + (52 + t) ≤ e ∧ e ≤ d + (52 + t) + 2 := by
    intro t; induction t with
    | zero => exact ⟨1378, 1430, hbg.1, hbg.2, by decide, by decide, by decide⟩
    | succ t ih =>
      obtain ⟨d, e, ha, hb, hw, hlo, hhi⟩ := ih
      refine ⟨e, d + (2 * (52 + t) + 3), hb, fun i => ?_, by omega, by omega, by omega⟩
      obtain ⟨hbn, hbm, hbz⟩ := hb i
      obtain ⟨han, ham, haz⟩ := ha (i - (2 * (52 + t) + 3))
      dsimp only
      rw [show 52 + (t + 1) + 1 = (52 + t) + 2 by omega, v, coeff_add, coeff_X_pow_mul']
      split_ifs with h
      · by_cases hi : i + 49 ≤ e
        · have := hbm (by omega) hi; omega
        · by_cases hj : i + 49 ≤ d + (2 * (52 + t) + 3)
          · have := ham (by omega) (by omega); omega
          · have := hbz (by omega); omega
      · simp only [add_zero]; omega
  intro h
  apply h 21
  refine ((Finset.range 52).biUnion fun n =>
    (Finset.range ((v n).natDegree + 1)).image fun i => (n, i)).finite_toSet.subset ?_
  rintro ⟨n, i⟩ ⟨hi, heq⟩
  have hn : n < 52 := by
    by_contra! hn
    obtain ⟨d, _, ha, _⟩ := hev (n - 52)
    exact (((show 52 + (n - 52) = n by omega) ▸ ha) i).1 heq
  exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr hn,
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩⟩
