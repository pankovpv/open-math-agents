import OMAStatements.S_oeis_a267920

open PowerSeries OMA.S_oeis_a267920

private def rep : ℕ → ℕ
  | 0 => 0
  | m + 1 => 10 * rep m + 1

theorem OMA.solution : type_of% @OMA.S_oeis_a267920.main := by
  let gap (p : ℤ) : Row := fun x => decide (x ≠ p)
  have rb (l c r : Bool) : rule l c r = (l || !c) := by cases l <;> cases c <;> cases r <;> decide
  have sg : ∀ n, state (n + 1) = gap (n : ℤ) := fun n => by
    induction n with
    | zero =>
      funext x; change rule (initial (x - 1)) (initial x) (initial (x + 1)) = gap 0 x
      by_cases h : x = 0
      · subst x; decide
      · simp [rb, initial, gap, h]
    | succ n ih =>
      funext x; change step (state (n + 1)) x = gap ((n + 1 : ℕ) : ℤ) x
      rw [ih]; simp only [step, rb]
      by_cases h : x - 1 = (n : ℤ)
      · simp [gap, show x = (n : ℤ) + 1 by omega]
      · simp [gap, h, show x ≠ (n : ℤ) + 1 by omega]
  have e1 : ∀ (g : Row) (l : ℤ) (m : ℕ), (∀ k < m, g (l + (k : ℤ)) = true) → encode g l m = rep m := fun g l m => by
    induction m with | zero => intro _; rfl | succ m ih => intro h; rw [encode, rep, ih fun k hk => h k (by omega), h m (by omega)]; rfl
  have af (n : ℕ) : a (n + 1) = 100 * rep (2 * n + 1) + 1 := by
    let l : ℤ := -((n + 1 : ℕ) : ℤ)
    have h0 : gap (n : ℤ) (l + ((2 * n + 1 : ℕ) : ℤ)) = false := by rw [show l + ((2 * n + 1 : ℕ) : ℤ) = (n : ℤ) by dsimp [l]; omega]; simp [gap]
    have h1 : gap (n : ℤ) (l + ((2 * n + 1 + 1 : ℕ) : ℤ)) = true := decide_eq_true (by dsimp [l]; omega)
    have hp := e1 (gap (n : ℤ)) l (2 * n + 1) fun k hk => by simp [gap, show l + (k : ℤ) ≠ (n : ℤ) by dsimp [l]; omega]
    rw [a, sg, show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega]
    change 10 * (10 * encode (gap (n : ℤ)) l (2 * n + 1) + bit (gap (n : ℤ) (l + ((2 * n + 1 : ℕ) : ℤ)))) +
      bit (gap (n : ℤ) (l + ((2 * n + 1 + 1 : ℕ) : ℤ))) = _
    rw [hp, h0, h1]; simp [bit]; ring
  have aj (n : ℕ) : (a (n + 2) : ℤ) = 100 * (a (n + 1) : ℤ) + 1001 := by
    rw [show n + 2 = (n + 1) + 1 from rfl, af (n + 1), af n, show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega]
    simp only [rep, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]; ring
  have hrec (n : ℕ) (hn : 2 < n) : (a n : ℤ) = 101 * (a (n - 1) : ℤ) - 100 * (a (n - 2) : ℤ) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have h0 := aj k; have h1 := aj (k + 1)
    change (a (k + 3) : ℤ) = 100 * (a (k + 2) : ℤ) + 1001 at h1
    simp only [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega]; omega
  refine ⟨hrec, ?_⟩
  rw [show series * ((1 - X) * (1 - 100 * X)) = series - (series * C (101 : ℤ)) * X ^ 1 + (series * C (100 : ℤ)) * X ^ 2 by simp only [pow_one, map_ofNat]; ring,
    show (1 + 1000 * X ^ 2 : ℤ⟦X⟧) = 1 + C (1000 : ℤ) * X ^ 2 by simp]
  ext n; simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mul_C, coeff_C, coeff_one, series, coeff_mk]
  by_cases hn : n < 3
  · interval_cases n <;> decide
  · have := hrec n (by omega)
    simp only [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega), if_neg (show n ≠ 0 by omega), if_neg (show n - 2 ≠ 0 by omega)]; omega
