import OMAStatements.S_oeis_a345651
open PowerSeries OMA.S_oeis_a345651

private noncomputable def θ (k : ℚ) (g : ℚ⟦X⟧) : ℚ⟦X⟧ := (1 + X) * d⁄dX ℚ g - C k * g

private lemma sh (k : ℚ) (g : ℚ⟦X⟧) : θ k ((1 + X) * g) = (1 + X) * θ (k - 1) g := by
  simp only [θ, Derivation.leibniz, map_add, derivative_X, Derivation.map_one_eq_zero,
    smul_eq_mul, map_sub, map_one]; ring

private lemma ps (n : ℕ) :
    θ (n + 1) (((1 + X) * log ℚ) ^ (n + 1)) = C ((n : ℚ) + 1) * ((1 + X) * ((1 + X) * log ℚ) ^ n) := by
  have h : (1 + X) * d⁄dX ℚ (log ℚ) = 1 := by
    ext (_ | m) <;> simp [deriv_log, add_mul, coeff_succ_X_mul, pow_succ]
  have hf : (1 + X) * d⁄dX ℚ ((1 + X) * log ℚ) = (1 + X) + (1 + X) * log ℚ := by
    simp only [Derivation.leibniz, map_add, derivative_X, Derivation.map_one_eq_zero, smul_eq_mul]
    linear_combination (1 + X) * h
  simp only [θ, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
  rw [show ((n + 1 : ℕ) : ℚ⟦X⟧) = C ((n : ℚ) + 1) by simp]
  linear_combination C ((n : ℚ) + 1) * ((1 + X) * log ℚ) ^ n * hf

private lemma ct (k : ℚ) (g : ℚ⟦X⟧) (n : ℕ) :
    (n.factorial : ℚ) * coeff n (θ k g) =
      ((n + 1).factorial : ℚ) * coeff (n + 1) g + ((n : ℚ) - k) * ((n.factorial : ℚ) * coeff n g) := by
  rcases n with _ | n
  · simp only [θ, add_mul, one_mul, map_sub, map_add, coeff_zero_X_mul, coeff_derivative, coeff_C_mul]; simp; ring
  · simp only [θ, add_mul, one_mul, map_sub, map_add, coeff_succ_X_mul, coeff_derivative,
      coeff_C_mul, Nat.factorial_succ]; push_cast; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a345651.main := fun n hn => by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have lin (k c : ℚ) (g : ℚ⟦X⟧) : θ k (C c * g) = C c * θ k g := by
    simp only [θ, Derivation.leibniz, derivative_C, smul_eq_mul]; ring
  have p4 := ps 3; have p3 := ps 2; have p2 := ps 1; have p1 := ps 0
  norm_num at p4 p3 p2 p1
  have f4 : θ 4 (θ 4 (θ 4 (θ 4 (((1 + X) * log ℚ) ^ 4)))) = C 24 * (1 + X) ^ 4 := by
    norm_num [lin, sh, p4, p3, p2, p1]; simp only [map_ofNat]; ring
  have u4 : coeff (r + 5) (((1 : ℚ⟦X⟧) + X) ^ 4) = 0 := by
    rw [show ((1 : ℚ⟦X⟧) + X) ^ 4 = C 1 + X * (C 4 + X * (C 6 + X * (C 4 + X * C 1))) by
      simp only [map_one, map_ofNat]; ring]
    simp [coeff_succ_X_mul, coeff_X]
  have hz : ((r + 5).factorial : ℚ) * coeff (r + 5) (θ 4 (θ 4 (θ 4 (θ 4 (((1 + X) * log ℚ) ^ 4))))) = 0 := by
    rw [f4, coeff_C_mul, u4]; simp
  simp only [ct] at hz
  norm_num [add_assoc] at hz
  simp only [show r + 9 - 1 = r + 8 from rfl, show r + 9 - 2 = r + 7 from rfl,
    show r + 9 - 3 = r + 6 from rfl, show r + 9 - 4 = r + 5 from rfl, a, egf]
  push_cast at hz ⊢; linear_combination (1 / 24 : ℚ) * hz
