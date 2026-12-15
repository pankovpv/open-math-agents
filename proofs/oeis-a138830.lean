import OMAStatements.S_oeis_a138830
import Mathlib

open OMA.S_oeis_a138830 PowerSeries

private instance : DecidablePred isImperfect := fun n =>
  inferInstanceAs (Decidable (0 < n ∧ ∑ d ∈ n.properDivisors, d ≠ n))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private lemma perf_below :
    (Finset.range 498).filter (fun n => ∑ d ∈ n.properDivisors, d = n) = {0, 6, 28, 496} := by
  decide

theorem OMA.solution : type_of% @OMA.S_oeis_a138830.main := by
  have himp n (hn : n < 498) : isImperfect n ↔ n ≠ 0 ∧ n ≠ 6 ∧ n ≠ 28 ∧ n ≠ 496 := by
    have h := Finset.ext_iff.mp perf_below n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at h
    unfold isImperfect; omega
  let e n := (if 0 < n then 1 else 0) + (if 6 < n then 1 else 0) + (if 28 < n then 1 else 0) + (if 496 < n then 1 else 0)
  have hcnt n (hn : n ≤ 498) : Nat.count isImperfect n + e n = n := by
    induction n with
    | zero => simp [e]
    | succ n ih =>
      have ih := ih (by omega); rw [Nat.count_succ]
      by_cases hp : isImperfect n
      · rw [if_pos hp]; have := (himp n (by omega)).1 hp; dsimp [e] at ih ⊢; split_ifs at ih ⊢ <;> omega
      · rw [if_neg hp]; have : ¬ (n ≠ 0 ∧ n ≠ 6 ∧ n ≠ 28 ∧ n ≠ 496) := fun h => hp ((himp n (by omega)).2 h)
        dsimp [e] at ih ⊢; split_ifs at ih ⊢ <;> omega
  have hnth m t (ht : t < 498) (hp : t ≠ 0 ∧ t ≠ 6 ∧ t ≠ 28 ∧ t ≠ 496) (hc : t - e t = m) :
      Nat.nth isImperfect m = t := by
    have := hcnt t (by omega)
    rw [show m = Nat.count isImperfect t by omega]; exact Nat.nth_count ((himp t ht).2 hp)
  have ha1 : a 1 = 2 := hnth _ _ (by norm_num) (by omega) (by simp [e])
  have ha2 : a 2 = 4 := hnth _ _ (by norm_num) (by omega) (by simp [e])
  have hmid j (h1 : 3 ≤ j) (h2 : j ≤ 13) : a j = 2 * j + 1 :=
    hnth _ _ (by omega) (by omega) (by dsimp [e]; split_ifs <;> omega)
  have hhi j (h1 : 14 ≤ j) (h2 : j ≤ 246) : a j = 2 * j + 2 :=
    hnth _ _ (by omega) (by omega) (by dsimp [e]; split_ifs <;> omega)
  have ha247 : a 247 = 497 := hnth _ _ (by norm_num) (by omega) (by simp [e])
  let D : ℚ⟦X⟧ := X ^ 2 - 2 * X + 1
  let N : ℚ⟦X⟧ := -X ^ 14 + X ^ 13 - X ^ 3 + X ^ 2 + 2
  have hAD : A * D = C 1 * (A * X ^ 2) - C 2 * (A * X ^ 1) + A := by simp only [D, map_one, map_ofNat]; ring
  have hc0 : coeff 0 (A * D) = a 1 := by rw [hAD]; simp [A]
  have hc1 : coeff 1 (A * D) = (a 2 : ℚ) - 2 * a 1 := by rw [hAD]; simp [coeff_mul_X_pow', A]; ring
  have hc2 k : coeff (k + 2) (A * D) = (a (k + 1) : ℚ) - 2 * a (k + 2) + a (k + 3) := by
    rw [hAD]
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', A, coeff_mk, one_mul,
      if_pos (show 2 ≤ k + 2 by omega), if_pos (show 1 ≤ k + 2 by omega),
      show k + 2 - 2 + 1 = k + 1 by omega, show k + 2 - 1 + 1 = k + 2 by omega]
  have hcN k : coeff k N = (if k = 0 then 2 else 0) + (if k = 2 then 1 else 0) - (if k = 3 then 1 else 0) +
      (if k = 13 then 1 else 0) - (if k = 14 then 1 else 0) := by
    rw [show N = C 2 * X ^ 0 + C 1 * X ^ 2 - C 1 * X ^ 3 + C 1 * X ^ 13 - C 1 * X ^ 14 by
      simp only [N, map_one, map_ofNat]; ring]
    simp only [map_add, map_sub, coeff_C_mul_X_pow]
  have hDne : constantCoeff D ≠ 0 := by simp [D]
  have hGD : G * D = N := by change N * D⁻¹ * D = N; rw [mul_assoc, PowerSeries.inv_mul_cancel _ hDne, mul_one]
  refine ⟨fun k hk => ?_, fun h => ?_⟩
  · have h2 : (X : ℚ⟦X⟧) ^ 246 ∣ A - G := by
      rw [show A - G = (A * D - N) * D⁻¹ by rw [← hGD, ← sub_mul, mul_assoc, PowerSeries.mul_inv_cancel _ hDne, mul_one]]
      refine Dvd.dvd.mul_right (X_pow_dvd_iff.2 fun m hm => ?_) _
      rw [map_sub, sub_eq_zero, hcN]
      rcases Nat.lt_or_ge m 16 with hs | hs
      · interval_cases m <;> simp only [hc0, hc1, hc2] <;> norm_num [ha1, ha2, hmid, hhi]
      · obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
        rw [hc2, hhi (j + 1) (by omega) (by omega), hhi (j + 2) (by omega) (by omega), hhi (j + 3) (by omega) (by omega)]
        simp (disch := omega) only [if_neg]; push_cast; ring
    have := X_pow_dvd_iff.1 h2 k (by omega); rwa [map_sub, sub_eq_zero] at this
  · have : coeff 246 (A * D) = coeff 246 N := by rw [h, hGD]
    rw [show (246 : ℕ) = 244 + 2 by norm_num, hc2, hcN, hhi 245 (by norm_num) (by norm_num),
      hhi 246 (by norm_num) (by norm_num), ha247] at this
    norm_num at this
