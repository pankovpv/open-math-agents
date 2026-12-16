import OMAStatements.S_oeis_a154138

open OMA.S_oeis_a154138 PowerSeries

private def XY : ℕ → ℕ × ℕ
  | 0 => (3, 2)
  | 1 => (7, 3)
  | j + 2 => (3 * (XY j).1 + 8 * (XY j).2, (XY j).1 + 3 * (XY j).2)

private lemma pell : ∀ j, (XY j).1 ^ 2 + 23 = 8 * (XY j).2 ^ 2
  | 0 | 1 => rfl
  | j + 2 => by have := pell j; simp only [XY]; nlinarith

private lemma oddX : ∀ j, (XY j).1 % 2 = 1
  | 0 | 1 => rfl
  | j + 2 => by have := oddX j; simp only [XY]; omega

private lemma mono : ∀ j, (XY j).1 < (XY (j + 1)).1 ∧ (XY j).2 < (XY (j + 1)).2
  | 0 | 1 => by decide
  | j + 2 => by have := mono j; simp only [XY]; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a154138.main := by
  let f (j : ℕ) := (XY j).1 / 2
  have key (k m : ℕ) : 3 + k * (k + 1) / 2 = m ^ 2 ↔ (2 * k + 1) ^ 2 + 23 = 8 * m ^ 2 := by
    have := Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
    rw [show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring]
    generalize k * (k + 1) / 2 = T at *; generalize k * (k + 1) = U at *; generalize m ^ 2 = M; omega
  have comp : ∀ Y X : ℕ, X ^ 2 + 23 = 8 * Y ^ 2 → ∃ j, XY j = (X, Y) := fun Y => by
    induction Y using Nat.strong_induction_on with
    | _ Y ih =>
      intro X h
      rcases Nat.lt_or_ge Y 6 with hY | hY
      · have : X < 17 := by nlinarith
        interval_cases Y <;> interval_cases X <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | omega
      · have h1 : 8 * Y < 3 * X := by nlinarith
        have h3 : X < 3 * Y := by nlinarith
        obtain ⟨j, hj⟩ := ih (3 * Y - X) (by omega) (3 * X - 8 * Y) (by zify [h1.le, h3.le]; nlinarith)
        exact ⟨j + 2, by simp only [XY, hj]; ext <;> simp <;> omega⟩
  have Pf (j : ℕ) : P (f j) := ⟨_, (key _ _).2 (by rw [show 2 * f j + 1 = (XY j).1 by have := oddX j; dsimp [f]; omega]; exact pell j)⟩
  have fm : StrictMono f := strictMono_nat_of_lt_succ fun j => by have := (mono j).1; have := oddX j; have := oddX (j + 1); dsimp [f]; omega
  have neq (j : ℕ) : Nat.nth P j = f j := by
    have hS : ∀ n : ℕ, n ∈ {n : ℕ | ∀ hf : Set.Finite (Set.ofPred P), n < hf.toFinset.card} :=
      fun _ hf => absurd hf (Set.infinite_of_injective_forall_mem fm.injective Pf)
    refine (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := P) f (fun k ⟨m, hm⟩ => ?_) (fun i _ => Pf i) (fun _ _ _ _ hij => fm hij) (hS j)).symm
    obtain ⟨j, hj⟩ := comp m _ ((key k m).1 hm)
    exact ⟨j, hS j, by dsimp [f]; rw [hj]; omega⟩
  have hrec (n : ℕ) (hn : 5 < n) : (a n : ℤ) = a (n - 1) + 6 * a (n - 2) - 6 * a (n - 3) - a (n - 4) + a (n - 5) := by
    have fr (j : ℕ) : (f (j + 4) : ℤ) = 6 * f (j + 2) - f j + 2 := by
      have : (XY (j + 4)).1 + (XY j).1 = 6 * (XY (j + 2)).1 := by simp only [XY]; ring
      have := oddX j; have := oddX (j + 2); have := oddX (j + 4); dsimp [f]; omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    simp only [a, neq]; simp; have : (f (m + 5) : ℤ) = _ := fr (m + 1); linarith [fr m]
  refine ⟨hrec, ?_⟩
  set A : ℚ⟦X⟧ := mk _ with hA
  rw [show A * ((1 - X) * (X ^ 2 - 2 * X - 1) * (X ^ 2 + 2 * X - 1)) = A - A * X ^ 1 - C 6 * (A * X ^ 2) + C 6 * (A * X ^ 3) + A * X ^ 4 - A * X ^ 5 by rw [map_ofNat]; ring,
    show (X * (1 + 2 * X + 3 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4) : ℚ⟦X⟧) = X ^ 1 + X ^ 2 * C 2 + X ^ 3 * C 3 - X ^ 4 * C 2 - X ^ 5 * C 2 by simp only [map_ofNat]; ring]
  ext n; simp only [map_sub, map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', hA, coeff_mk, coeff_X_pow]
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n <;> simp [a, neq, f, XY] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have h := congrArg (Int.cast : ℤ → ℚ) (hrec (m + 6) (by omega))
    push_cast at h; simp at h ⊢; linear_combination h
