import OMAStatements.S_oeis_a293181

open OMA.S_oeis_a293181 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a293181.main := by
  let α : ℚ⟦X⟧ := mk fun m => (a85 m : ℚ) / m.factorial
  let β : ℚ⟦X⟧ := mk fun m => (a38205 m : ℚ) / m.factorial
  let Φ (n : ℕ) : ℚ⟦X⟧ := mk fun m => (m : ℚ) ^ n * coeff m α
  let τ (n : ℕ) : ℚ⟦X⟧ := mk fun k => (T n k : ℚ)
  let Γ : ℚ⟦X⟧ := (1 - X) * β
  have hdα : derivative ℚ α = (1 + X) * α := PowerSeries.ext fun m => by
    rw [coeff_derivative, add_mul, one_mul, map_add]
    rcases m with _ | m
    · simp [α, a85]
    · rw [coeff_succ_X_mul]; simp only [α, coeff_mk]
      rw [show m + 1 + 1 = m + 2 from rfl, a85, Nat.factorial_succ (m + 1), Nat.factorial_succ m]
      push_cast; field_simp (disch := positivity)
  have hdβ : (1 - X) * derivative ℚ β = X ^ 2 * β := PowerSeries.ext fun m => by
    rw [sub_mul, one_mul, map_sub]
    rcases m with _ | _ | m
    · simp [β, coeff_derivative, a38205]
    · rw [coeff_succ_X_mul, coeff_derivative, coeff_derivative, pow_two, mul_assoc, coeff_succ_X_mul, coeff_zero_X_mul]
      simp [β, a38205]
    · rw [coeff_succ_X_mul, coeff_derivative, coeff_derivative, pow_two, mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul]
      simp only [β, coeff_mk]
      rw [show m + 1 + 1 + 1 = m + 3 from rfl, a38205, show m + 3 = m + 2 + 1 from rfl,
        Nat.factorial_succ (m + 2), show m + 1 + 1 = m + 2 from rfl, Nat.factorial_succ (m + 1), Nat.factorial_succ m]
      push_cast; field_simp (disch := positivity); ring
  have hdΓ : derivative ℚ Γ = -((1 + X) * Γ) := by
    dsimp only [Γ]; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_sub, derivative_X, Derivation.map_one_eq_zero]
    linear_combination hdβ
  have hαΓ : α * Γ = 1 := by
    have hd : derivative ℚ (α * Γ) = 0 := by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hdα, hdΓ]; ring
    have hc : α * Γ = C (constantCoeff (α * Γ)) := PowerSeries.ext fun m => by
      rcases m with _ | m
      · simp
      · have := congrArg (coeff m) hd; rw [coeff_derivative, map_zero] at this
        rw [coeff_C, if_neg (by omega)]
        exact (mul_eq_zero.1 this).resolve_right (by positivity)
    rw [hc, map_mul]; simp [α, β, Γ, a85, a38205]
  have hcθ (f : ℚ⟦X⟧) m : coeff m (X * derivative ℚ f) = (m : ℚ) * coeff m f := by
    rcases m with _ | m
    · simp
    · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
  have hτeq n : τ n = Φ n * Γ := by
    induction n with
    | zero =>
      rw [show Φ 0 = α from PowerSeries.ext fun m => by simp [Φ], hαΓ]
      exact PowerSeries.ext fun k => by simp [τ, T, coeff_one]
    | succ n ih =>
      have hτs : τ (n + 1) = X * derivative ℚ (τ n) + (X + X ^ 2) * τ n := PowerSeries.ext fun k => by
        rw [map_add, hcθ, add_mul, map_add, pow_two, mul_assoc]
        rcases k with _ | _ | k <;> simp only [coeff_succ_X_mul, coeff_zero_X_mul, τ, coeff_mk, T] <;> push_cast <;> ring
      have hΦs : Φ (n + 1) = X * derivative ℚ (Φ n) := PowerSeries.ext fun m => by
        rw [hcθ]; simp only [Φ, coeff_mk]; ring
      rw [hτs, ih, hΦs, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hdΓ]; ring
  have hcΦβ n k : coeff k (Φ n * β) = R n k := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (Φ n) * coeff j β), R]
    exact Finset.sum_congr rfl fun m _ => by simp only [Φ, α, β, coeff_mk]; field_simp (disch := positivity)
  intro n k
  have h := congrArg (coeff k) (hτeq n); simp only [τ, coeff_mk] at h
  rw [h, show Φ n * Γ = Φ n * β - X * (Φ n * β) by dsimp only [Γ]; ring, map_sub]
  rcases k with _ | k
  · simp [hcΦβ]
  · rw [coeff_succ_X_mul, hcΦβ, hcΦβ, if_neg (by omega), Nat.add_sub_cancel]
