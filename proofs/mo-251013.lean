import OMAStatements.S_mo_251013

theorem OMA.solution : type_of% @OMA.S_mo_251013.main := by
  intro s hs1 hs2
  have hlog : Real.log (s - 1) < 0 := Real.log_neg (by linarith) (by linarith)
  have hzeta_eq : riemannZeta (s : ℂ) = ∑' n : ℕ, 1 / (n : ℂ) ^ (s : ℂ) := by
    apply zeta_eq_tsum_one_div_nat_cpow
    simp [hs1]
  have hterm : ∀ n : ℕ, (1 / (n : ℂ) ^ (s : ℂ)) = (((1 / (n : ℝ) ^ s : ℝ) : ℂ)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (by linarith : s ≠ 0)
      have hsr0 : s ≠ 0 := by linarith
      simp [Complex.zero_cpow hs0, Real.zero_rpow hsr0]
    · rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg n)]
      simp
  have hre : (riemannZeta (s : ℂ)).re = ∑' n : ℕ, (1 / (n : ℝ) ^ s) := by
    rw [hzeta_eq]
    simp_rw [hterm]
    rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  have hsum : Summable (fun n : ℕ => (1 / (n : ℝ) ^ s)) :=
    Real.summable_one_div_nat_rpow.mpr hs1
  have hpos : (0 : ℝ) < (riemannZeta (s : ℂ)).re := by
    rw [hre]
    have h1 : (1 / ((1 : ℕ) : ℝ) ^ s) ≤ ∑' n : ℕ, (1 / (n : ℝ) ^ s) :=
      hsum.le_tsum 1 (fun n _ => by positivity)
    have h1eq : (1 / ((1 : ℕ) : ℝ) ^ s) = 1 := by simp
    linarith
  exact mul_neg_of_neg_of_pos hlog hpos
