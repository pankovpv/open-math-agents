import OMAStatements.S_mo_266213

open OMA.S_mo_266213 intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_266213.main := by
  intro a ha N hN B f ⟨p, m⟩ ⟨q, n⟩ hij
  simp only [prodDisk, f]
  have key : ∀ r, (∫ t in (0 : ℝ)..2 * Real.pi,
      r * ((B p).R m r * Real.cos ((p : ℝ) / 2 * t)) * ((B q).R n r * Real.cos ((q : ℝ) / 2 * t))) =
      (r * (B p).R m r * (B q).R n r) *
        ∫ t in (0 : ℝ)..2 * Real.pi, Real.cos ((p : ℝ) / 2 * t) * Real.cos ((q : ℝ) / 2 * t) :=
    fun r => by rw [← integral_const_mul]; congr 1; funext t; ring
  simp_rw [key]; rw [integral_mul_const]
  by_cases hpq : p = q
  · subst hpq
    have hmn : m ≠ n := fun h => hij (by rw [h])
    let Bp := B p
    have hderiv : ∀ x ∈ Set.Ioo 0 a, HasDerivAt
        (fun r => r * (deriv (Bp.R m) r * Bp.R n r - Bp.R m r * deriv (Bp.R n) r))
        ((Bp.k n ^ 2 - Bp.k m ^ 2) * (x * Bp.R m x * Bp.R n x)) x := fun x hx => by
      have h := ((Bp.ode m x hx).mul (Bp.smooth n x hx).hasDerivAt).sub
        ((Bp.smooth m x hx).hasDerivAt.mul (Bp.ode n x hx))
      rw [show (fun r => r * (deriv (Bp.R m) r * Bp.R n r - Bp.R m r * deriv (Bp.R n) r)) =
        ((fun t => t * deriv (Bp.R m) t) * Bp.R n - Bp.R m * fun t => t * deriv (Bp.R n) t) by
        funext t; simp only [Pi.mul_apply, Pi.sub_apply]; ring]
      exact h.congr_deriv (by ring)
    have hW := integral_eq_sub_of_hasDerivAt_of_le
      (f := fun r => r * (deriv (Bp.R m) r * Bp.R n r - Bp.R m r * deriv (Bp.R n) r)) ha.le
      (fun x hx => by
        rcases eq_or_lt_of_le hx.1 with rfl | h0
        · exact Bp.flux m n
        rcases eq_or_lt_of_le hx.2 with h1 | h1
        · rw [h1]
          exact continuousWithinAt_id.mul
            (((Bp.edge m).mul (Bp.cont n a ⟨ha.le, le_rfl⟩)).sub
              ((Bp.cont m a ⟨ha.le, le_rfl⟩).mul (Bp.edge n)))
        · exact (hderiv x ⟨h0, h1⟩).continuousAt.continuousWithinAt)
      hderiv
      (ContinuousOn.intervalIntegrable <| by
        rw [Set.uIcc_of_le ha.le]
        exact continuousOn_const.mul ((continuousOn_id.mul (Bp.cont m)).mul (Bp.cont n)))
    rw [integral_const_mul] at hW
    simp only [Bp.neumann, zero_mul, mul_zero, sub_self] at hW
    have hk : Bp.k n ^ 2 - Bp.k m ^ 2 ≠ 0 := fun h =>
      hmn (Bp.inj (by nlinarith [Bp.pos n, Bp.pos m])).symm
    rw [(mul_eq_zero.mp hW).resolve_left hk, zero_mul]
  · set A : ℝ := (p : ℝ) / 2; set C : ℝ := (q : ℝ) / 2
    have h1 : A - C ≠ 0 := by
      intro h; dsimp [A, C] at h; exact hpq (by exact_mod_cast (by linarith : (p : ℝ) = q))
    have h2 : A + C ≠ 0 := by
      have : (0 : ℝ) < (p : ℝ) + q := by exact_mod_cast (by omega : 0 < p + q)
      dsimp [A, C]; linarith
    have hang : ∫ t in (0 : ℝ)..2 * Real.pi, Real.cos (A * t) * Real.cos (C * t) = 0 := by
      rw [integral_eq_sub_of_hasDerivAt
        (f := fun t => Real.sin ((A - C) * t) / (2 * (A - C)) + Real.sin ((A + C) * t) / (2 * (A + C)))]
      · have s1 : Real.sin ((A - C) * (2 * Real.pi)) = 0 := by
          rw [← Real.sin_int_mul_pi ((p : ℤ) - q)]; congr 1; simp [A, C]; ring
        have s2 : Real.sin ((A + C) * (2 * Real.pi)) = 0 := by
          rw [← Real.sin_nat_mul_pi (p + q)]; congr 1; simp [A, C]; ring
        simp [s1, s2]
      · intro t _
        convert ((((hasDerivAt_id t).const_mul (A - C)).sin).div_const (2 * (A - C))).add
          ((((hasDerivAt_id t).const_mul (A + C)).sin).div_const (2 * (A + C))) using 1
        · rfl
        simp only [id, mul_one]
        rw [show (A - C) * t = A * t - C * t by ring, show (A + C) * t = A * t + C * t by ring,
          Real.cos_sub, Real.cos_add]
        field_simp; ring
      · exact (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [hang, mul_zero]
