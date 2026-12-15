import OMAStatements.S_oeis_a227776

-- Problem: A227776: a(n) = 6*n^2 + 1.
-- Upstream: formal-conjectures statements/oeis-a227776.lean:0 (declaration OMA.S_oeis_a227776.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: for m >= 1 and t = 1/m, t - t^3/6 < sin t < t (Real.sin_gt_sub_cube, Real.sin_lt)
-- and sin t <= t - t^3/6 + t^5/100 (Real.sin_bound). Hence 1 - 1/(6m^2) < s(m) < 1 and
-- s(m)(6m^2+1) <= 6m^2. So c/d = 6n^2/(6n^2+1) splits s(n) < s(n+1), and for d <= 6n^2 every
-- c/d < 1 has c/d <= 1 - 1/d <= 1 - 1/(6n^2) < s(n).

open OMA.S_oeis_a227776 in
theorem OMA.solution : type_of% @OMA.S_oeis_a227776.main := by
  have hsb (m : ℕ) (hm : 1 ≤ m) :
      1 - (1 / (m : ℝ)) ^ 2 / 6 < s m ∧ s m < 1 ∧ s m * (6 * (m : ℝ) ^ 2 + 1) ≤ 6 * (m : ℝ) ^ 2 := by
    have hM : (1 : ℝ) ≤ m := mod_cast hm
    have hM0 : (0 : ℝ) < m := by linarith
    set t : ℝ := 1 / m
    have h : (m : ℝ) * t = 1 := mul_one_div_cancel hM0.ne'
    have ht0 : 0 < t := by positivity
    have hsu0 := Real.sin_bound (show |t| ≤ 1 by rw [abs_of_pos ht0]; nlinarith)
    rw [abs_of_pos ht0] at hsu0
    have hsu : Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 100 := by linarith [(abs_le.mp hsu0).2]
    have hA : Real.sin t * (6 + t ^ 2) ≤ 6 * t := by
      have ht2 : t ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hsu (by positivity : (0 : ℝ) ≤ 6 + t ^ 2),
        mul_nonneg (pow_nonneg ht0.le 5) (sub_nonneg.2 ht2), pow_nonneg ht0.le 5]
    refine ⟨?_, ?_, ?_⟩
    · have := mul_lt_mul_of_pos_left (Real.sin_gt_sub_cube ht0) hM0
      have e0 : (m : ℝ) * (t - t ^ 3 / 6) = 1 - t ^ 2 / 6 := by linear_combination (1 - t ^ 2 / 6) * h
      unfold s; linarith
    · have := mul_lt_mul_of_pos_left (Real.sin_lt ht0) hM0; unfold s; linarith
    · have p3 := mul_le_mul_of_nonneg_left hA (pow_nonneg hM0.le 3)
      have e1 : (m : ℝ) * Real.sin t * (6 * (m : ℝ) ^ 2 + 1) = (m : ℝ) ^ 3 * (Real.sin t * (6 + t ^ 2)) := by
        linear_combination (-(Real.sin t) * m * (m * t + 1)) * h
      have e2 : 6 * (m : ℝ) ^ 2 = (m : ℝ) ^ 3 * (6 * t) := by linear_combination (-6 * (m : ℝ) ^ 2) * h
      unfold s; linarith
  intro n hn
  have hN0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hl1, -, hU1⟩ := hsb n hn
  obtain ⟨hl2, hu2, -⟩ := hsb (n + 1) (by omega)
  have hl2' : 1 - (1 / ((n : ℝ) + 1)) ^ 2 / 6 < s (n + 1) := mod_cast hl2
  have hpos : (0 : ℝ) < 6 * (n : ℝ) ^ 2 + 1 := by positivity
  have hmid1 : s n ≤ 6 * (n : ℝ) ^ 2 / (6 * (n : ℝ) ^ 2 + 1) := (le_div_iff₀ hpos).2 hU1
  have hmid2 : 6 * (n : ℝ) ^ 2 / (6 * (n : ℝ) ^ 2 + 1) < s (n + 1) := by
    have hq : 6 * (n : ℝ) ^ 2 / (6 * (n : ℝ) ^ 2 + 1) ≤ 1 - (1 / ((n : ℝ) + 1)) ^ 2 / 6 := by
      rw [div_le_iff₀ hpos]; set u : ℝ := 1 / ((n : ℝ) + 1)
      have hmu : ((n : ℝ) + 1) * u = 1 := mul_one_div_cancel (by positivity)
      have hmu2 : ((n : ℝ) + 1) ^ 2 * u ^ 2 = 1 := by linear_combination (((n : ℝ) + 1) * u + 1) * hmu
      have hle := mul_le_mul_of_nonneg_left (show 6 * (n : ℝ) ^ 2 + 1 ≤ 6 * ((n : ℝ) + 1) ^ 2 by nlinarith) (sq_nonneg u)
      linarith
    linarith
  refine ⟨by linarith, by unfold IsSplitter a; exact ⟨by positivity, 6 * (n : ℤ) ^ 2, by push_cast; linarith, by push_cast; linarith⟩,
    fun d ⟨hd0, c, hc1, hc2⟩ => ?_⟩
  unfold a; by_contra hlt
  have hD0 : (0 : ℝ) < d := mod_cast hd0
  have hDle : (d : ℝ) ≤ 6 * (n : ℝ) ^ 2 := mod_cast (by omega : d ≤ 6 * n ^ 2)
  have hcd : (c : ℝ) ≤ (d : ℝ) - 1 := by
    have : c < (d : ℤ) := mod_cast (div_lt_one hD0).mp (by linarith : (c : ℝ) / d < 1)
    exact_mod_cast (by omega : c ≤ (d : ℤ) - 1)
  set t : ℝ := 1 / n
  have hnt : (n : ℝ) * t = 1 := mul_one_div_cancel hN0.ne'
  have hnt2 : (n : ℝ) ^ 2 * t ^ 2 = 1 := by linear_combination ((n : ℝ) * t + 1) * hnt
  have hDt : (d : ℝ) * t ^ 2 ≤ 6 := by linarith [mul_le_mul_of_nonneg_right hDle (sq_nonneg t)]
  have hcD : (c : ℝ) / d ≤ 1 - t ^ 2 / 6 := (div_le_iff₀ hD0).2 (by linarith)
  linarith
