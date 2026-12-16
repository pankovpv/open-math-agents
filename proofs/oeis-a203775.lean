import OMAStatements.S_oeis_a203775

open OMA.S_oeis_a203775 Complex Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a203775.main := by
  intro n hn
  let Q := ∏ k ∈ range n, (k ^ 2 + n ^ 2)
  have hp : ∀ m, (∏ i ∈ Ico 1 (2 * m + 1), ((i / 2) ^ 2 + n ^ 2)) * (0 ^ 2 + n ^ 2) =
      (m ^ 2 + n ^ 2) * ∏ k ∈ range m, (k ^ 2 + n ^ 2) ^ 2 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, prod_Ico_succ_top (by omega), prod_Ico_succ_top (by omega),
        prod_range_succ, show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega]
      calc (∏ i ∈ Ico 1 (2 * m + 1), ((i / 2) ^ 2 + n ^ 2)) * (m ^ 2 + n ^ 2) * ((m + 1) ^ 2 + n ^ 2) * (0 ^ 2 + n ^ 2)
          = ((∏ i ∈ Ico 1 (2 * m + 1), ((i / 2) ^ 2 + n ^ 2)) * (0 ^ 2 + n ^ 2)) * (m ^ 2 + n ^ 2) * ((m + 1) ^ 2 + n ^ 2) := by ring
        _ = _ := by rw [ih]; ring
  have hv : v (2 * n + 1) = v (2 * n) * (2 * Q ^ 2) := by
    unfold v; rw [prod_Icc_succ_top (by omega), show (2 * n + 1) / 2 = n by omega]
    congr 1; apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 0 ^ 2 + n ^ 2)
    rw [hp n, ← prod_pow]; dsimp [Q]; ring
  have hvp : 0 < v (2 * n) := by
    unfold v; refine prod_pos fun j _ => prod_pos fun i hi => ?_
    simp only [mem_Ico] at hi; exact Nat.add_pos_right _ (pow_pos (by omega) 2)
  have hvpos : (0 : ℝ) < v (2 * n) := by exact_mod_cast hvp
  have ha : a n = (Q : ℝ) := by
    unfold a; rw [hv, show ((v (2 * n) * (2 * Q ^ 2) : ℕ) : ℝ) / (2 * (v (2 * n) : ℝ)) = (Q : ℝ) ^ 2 by push_cast; field_simp,
      Real.sqrt_sq (by positivity)]
  rw [ha]
  set z : ℂ := I * n with hz
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hw (k : ℕ) : z + k ≠ 0 := fun h => by have := congrArg im h; simp [hz, hn0] at this
  have hw' (k : ℕ) : -z + k ≠ 0 := fun h => by have := congrArg im h; simp [hz, hn0] at this
  have gadd (w : ℂ) (h : ∀ k : ℕ, w + k ≠ 0) : ∀ m : ℕ, Gamma (w + m) = Gamma w * ∏ k ∈ range m, (w + k) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [show w + ((m + 1 : ℕ) : ℂ) = (w + m) + 1 by push_cast; ring, Gamma_add_one _ (h m), ih, prod_range_succ]; ring
  rw [show (1 - I) * n = -z + n by rw [hz]; ring, show (1 + I) * n = z + n by rw [hz]; ring, gadd _ hw' n, gadd _ hw n]
  have hrefl := Gamma_mul_Gamma_one_sub z
  rw [show 1 - z = -z + 1 by ring, Gamma_add_one _ (by simpa using hw' 0),
    show sin (Real.pi * z) = sinh (n * Real.pi) * I by rw [hz, ← sin_mul_I]; congr 1; ring] at hrefl
  have hsinh : sinh (n * Real.pi) ≠ 0 := by
    rw [← ofReal_natCast, ← ofReal_mul, ← ofReal_sinh]; exact_mod_cast (Real.sinh_pos_iff.mpr (by positivity)).ne'
  have key : Gamma z * Gamma (-z) * ((n : ℂ) * sinh (n * Real.pi)) = Real.pi := by
    rw [eq_div_iff (mul_ne_zero hsinh I_ne_zero)] at hrefl
    rw [hz] at hrefl ⊢
    linear_combination hrefl + ((n : ℂ) * Gamma (I * n) * Gamma (-(I * n)) * sinh (n * Real.pi)) * I_sq
  have hprod : (∏ k ∈ range n, (-z + k)) * (∏ k ∈ range n, (z + k)) = (Q : ℂ) := by
    rw [← prod_mul_distrib]; dsimp [Q]; push_cast
    exact prod_congr rfl fun k _ => by rw [hz]; ring_nf; rw [I_sq]; ring
  push_cast; rw [← hprod, eq_comm, div_eq_iff (by exact_mod_cast Real.pi_ne_zero)]
  linear_combination ((∏ k ∈ range n, (-z + k)) * (∏ k ∈ range n, (z + k))) * key
