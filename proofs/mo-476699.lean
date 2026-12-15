import OMAStatements.S_mo_476699
import Mathlib

open Filter Asymptotics Finset in
theorem OMA.solution : type_of% @OMA.S_mo_476699.main := by
  intro a ρ hρ0 hρ1 hB
  let c : ℕ → ℂ := fun n => ((n : ℝ) ^ ρ : ℝ)
  let S : ℕ → ℂ := fun N => ∑ n ∈ Icc 1 N, a n / c n
  have habel : ∀ N, ∑ n ∈ Icc 1 N, a n = S N * c N - ∑ k ∈ range N, S k * (c (k + 1) - c k) := by
    intro N
    induction N with
    | zero => simp [S]
    | succ N ih =>
      rw [sum_Icc_succ_top (by omega), sum_range_succ, ih]
      have hc : c (N + 1) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (N + 1 : ℕ)) ρ).ne'
      simp only [S, sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
      field_simp
      ring
  simp_rw [habel]
  refine (hB.mul_isBigO (isBigO_of_le (g := fun N : ℕ => (N : ℝ) ^ ρ) _ fun N => by simp [c]) |>.congr_right fun N => ?_).sub ?_
  · rw [← Real.rpow_add' (Nat.cast_nonneg N) (by norm_num)]
    simp
  · have hdiff : (fun k => c (k + 1) - c k) =O[atTop] fun k : ℕ => (k : ℝ) ^ (ρ - 1) := by
      refine IsBigO.of_bound 1 (eventually_atTop.2 ⟨1, fun k hk => ?_⟩)
      have hx : (0 : ℝ) < k := by exact_mod_cast hk
      have hnonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ ρ - (k : ℝ) ^ ρ :=
        sub_nonneg.2 (Real.rpow_le_rpow hx.le (by exact_mod_cast Nat.le_succ k) hρ0.le)
      have h1 : (1 + (k : ℝ)⁻¹) ^ ρ ≤ 1 + ρ * (k : ℝ)⁻¹ :=
        rpow_one_add_le_one_add_mul_self (by linarith [inv_nonneg.2 hx.le]) hρ0.le hρ1.le
      have hle : ((k + 1 : ℕ) : ℝ) ^ ρ - (k : ℝ) ^ ρ ≤ (k : ℝ) ^ (ρ - 1) := by
        have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) * (1 + (k : ℝ)⁻¹) := by push_cast; field_simp
        rw [hk1, Real.mul_rpow hx.le (by positivity), Real.rpow_sub_one hx.ne']
        have := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx.le ρ)
        nlinarith [div_nonneg (Real.rpow_nonneg hx.le ρ) hx.le,
          show (k : ℝ) ^ ρ * (1 + ρ * (k : ℝ)⁻¹) = (k : ℝ) ^ ρ + ρ * ((k : ℝ) ^ ρ / k) by field_simp]
      rw [show c (k + 1) - c k = (((k + 1 : ℕ) : ℝ) ^ ρ - (k : ℝ) ^ ρ : ℝ) by simp [c],
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg, one_mul, Real.norm_eq_abs]
      exact hle.trans (le_abs_self _)
    have hterm : (fun k => S k * (c (k + 1) - c k)) =o[atTop] fun _ : ℕ => (1 : ℝ) :=
      (hB.mul_isBigO hdiff).congr' (Eventually.of_forall fun _ => rfl)
        (eventually_atTop.2 ⟨1, fun k hk => by
          dsimp only; rw [← Real.rpow_add (by exact_mod_cast hk : (0 : ℝ) < k)]; simp⟩)
    simpa using hterm.sum_range (fun _ => zero_le_one) (by simpa using tendsto_natCast_atTop_atTop (R := ℝ))
