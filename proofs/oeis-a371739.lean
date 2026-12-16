import OMAStatements.S_oeis_a371739

open OMA.S_oeis_a371739

private def T (N r : ℕ) : ℚ := ∑ k ∈ Finset.range (r + 1), (N.choose k : ℚ)
private def S (p : ℕ) : ℚ := T (5 * p) p
private def b (p : ℕ) : ℚ := ((5 * p).choose p : ℚ)

private lemma T_succ (N r : ℕ) : T (N + 1) r = 2 * T N r - (N.choose r : ℚ) := by
  induction r with
  | zero => simp [T]; norm_num
  | succ r ih => simp only [T, Finset.sum_range_succ] at ih ⊢; rw [ih, Nat.choose_succ_succ']; push_cast; ring

private lemma cL (N k : ℕ) (hk : k ≤ N) : ((N + 1).choose k : ℚ) = (N.choose k : ℚ) * (N + 1) / ((N : ℚ) + 1 - k) := by
  have h2 : (N.choose k : ℚ) * ((N : ℚ) + 1) = ((N + 1).choose k : ℚ) * ((N : ℚ) + 1 - k) := by
    rw [← show ((N + 1 - k : ℕ) : ℚ) = (N : ℚ) + 1 - k by rw [Nat.cast_sub (by omega)]; push_cast; ring]
    exact_mod_cast Nat.choose_mul_succ_eq N k
  have : ((N : ℚ) + 1 - k) ≠ 0 := by
    have : (k : ℚ) ≤ N := by exact_mod_cast hk
    linarith
  field_simp; linarith

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a371739.main := by
  let q2 (x : ℚ) := (5 * x + 1) / (x + 1)
  let q3 (x : ℚ) := q2 x * (5 * x + 2) / (4 * x + 1)
  let q4 (x : ℚ) := q3 x * (5 * x + 3) / (4 * x + 2)
  let q5 (x : ℚ) := q4 x * (5 * x + 4) / (4 * x + 3)
  let rb (x : ℚ) := q5 x * (5 * x + 5) / (4 * x + 4)
  let rho (x : ℚ) := 16 * (4 * x / (x + 1)) - 8 * q2 x - 4 * q3 x - 2 * q4 x - q5 x
  have d2 (p : ℕ) : ((5 * p + 1).choose (p + 1) : ℚ) = b p * q2 p := by
    have h2 : ((5 * p : ℚ) + 1) * b p = ((5 * p + 1).choose (p + 1) : ℚ) * ((p : ℚ) + 1) := by
      unfold b; exact_mod_cast Nat.add_one_mul_choose_eq (5 * p) p
    have : ((p : ℚ) + 1) ≠ 0 := by positivity
    dsimp [q2]; field_simp; linarith
  have d3 (p : ℕ) : ((5 * p + 2).choose (p + 1) : ℚ) = b p * q3 p := by
    rw [show 5 * p + 2 = 5 * p + 1 + 1 by ring, cL _ _ (by omega), d2]; dsimp [q3]; push_cast; ring_nf
  have d4 (p : ℕ) : ((5 * p + 3).choose (p + 1) : ℚ) = b p * q4 p := by
    rw [show 5 * p + 3 = 5 * p + 2 + 1 by ring, cL _ _ (by omega), d3]; dsimp [q4]; push_cast; ring_nf
  have d5 (p : ℕ) : ((5 * p + 4).choose (p + 1) : ℚ) = b p * q5 p := by
    rw [show 5 * p + 4 = 5 * p + 3 + 1 by ring, cL _ _ (by omega), d4]; dsimp [q5]; push_cast; ring_nf
  have hb (p : ℕ) : b (p + 1) = b p * rb p := by
    rw [show b (p + 1) = ((5 * p + 4 + 1).choose (p + 1) : ℚ) by unfold b; rw [show 5 * (p + 1) = 5 * p + 4 + 1 by ring],
      cL _ _ (by omega), d5]; dsimp [rb]; push_cast; ring_nf
  have hS (p : ℕ) : S (p + 1) = 32 * S p + b p * rho p := by
    have c0 : ((5 * p).choose (p + 1) : ℚ) = b p * (4 * p) / (p + 1) := by
      have h := Nat.choose_succ_right_eq (5 * p) p; rw [show 5 * p - p = 4 * p by omega] at h
      have h' : ((5 * p).choose (p + 1) : ℚ) * ((p : ℚ) + 1) = b p * (4 * p) := by unfold b; exact_mod_cast h
      have : ((p : ℚ) + 1) ≠ 0 := by positivity
      field_simp; linarith
    have e1 : T (5 * p) (p + 1) = S p + ((5 * p).choose (p + 1) : ℚ) := by unfold S T; rw [Finset.sum_range_succ]
    rw [show S (p + 1) = T (5 * p + 4 + 1) (p + 1) by unfold S; rw [show 5 * (p + 1) = 5 * p + 4 + 1 by ring],
      T_succ, show 5 * p + 4 = 5 * p + 3 + 1 by ring, T_succ, show 5 * p + 3 = 5 * p + 2 + 1 by ring, T_succ,
      show 5 * p + 2 = 5 * p + 1 + 1 by ring, T_succ, T_succ, e1, c0, show 5 * p + 1 + 1 = 5 * p + 2 by ring,
      show 5 * p + 2 + 1 = 5 * p + 3 by ring, show 5 * p + 3 + 1 = 5 * p + 4 by ring, d2, d3, d4, d5]
    dsimp [rho]; ring
  intro n hn
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 4 := ⟨n - 4, by omega⟩
  simp only [Nat.reduceSubDiff]
  apply Int.cast_injective (α := ℚ); push_cast
  simp only [show ∀ m, (a m : ℚ) = S m from fun m => by unfold a S T; push_cast; rfl]
  rw [show p + 4 = p + 3 + 1 from rfl, hS, show p + 3 = p + 2 + 1 from rfl, hS,
    show p + 2 = p + 1 + 1 from rfl, hS, hS, hb (p + 2), hb (p + 1), hb p]
  dsimp [rho, rb, q5, q4, q3, q2]; push_cast
  have hp : (0 : ℚ) ≤ p := by positivity
  field_simp; ring
