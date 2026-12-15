import OMAStatements.S_oeis_a395839
import Mathlib

open PowerSeries

open OMA.S_oeis_a395839 in
theorem OMA.solution : type_of% @OMA.S_oeis_a395839.main := by
  let cz (p : ℕ) : PowerSeries (ZMod p) := map (Int.castRingHom (ZMod p)) catalanZ
  have hcc (p n : ℕ) : coeff n (cz p) = (catalan n : ZMod p) := by
    simp [cz, catalanZ, coeff_map, catalanSeries_coeff]
  have hceq (p : ℕ) : cz p ^ 2 * X + 1 = cz p := by
    simpa [cz, catalanZ] using congrArg (map (Int.castRingHom (ZMod p)))
      (congrArg (map (Nat.castRingHom ℤ)) catalanSeries_sq_mul_X_add_one)
  have hcsq (p n : ℕ) : coeff n (cz p ^ 2) = (catalan (n + 1) : ZMod p) := by
    have h := congrArg (coeff (n + 1)) (hceq p)
    rwa [map_add, coeff_succ_mul_X, coeff_one, if_neg (by omega), add_zero, hcc] at h
  have hfrob : ∀ (p : ℕ) [hp : Fact p.Prime] (f : PowerSeries (ZMod p)), f ^ p = expand p hp.out.ne_zero f := by
    intro p hp f
    have h := MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod p) p hp.out.ne_zero (f := f)
    rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at h; exact h.symm
  have hcf (p n : ℕ) : ((series.coeff n : ℤ) : ZMod p) = (10 : ZMod p) * (catalan (n + 1) : ZMod p) - (catalan n : ZMod p) := by
    have hmap : map (Int.castRingHom (ZMod p)) series = C (10 : ZMod p) * cz p ^ 2 - cz p := by
      simp [series, cz, map_ofNat]
    have h1 : ((series.coeff n : ℤ) : ZMod p) = coeff n (map (Int.castRingHom (ZMod p)) series) := by rw [coeff_map]; rfl
    rw [h1, hmap, map_sub, coeff_C_mul, hcsq, hcc]
  have hcat3 (j : ℕ) : (catalan (j + 2) : ZMod 3) - (catalan (j + 1) : ZMod 3) =
      if 3 ∣ j then (catalan (j / 3) : ZMod 3) else 0 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have key : cz 3 ^ 2 - cz 3 = X * cz 3 ^ 3 := by linear_combination -(cz 3) * hceq 3
    rw [hfrob 3 (cz 3)] at key
    have h := congrArg (coeff (j + 1)) key
    rwa [map_sub, hcsq, hcc, coeff_succ_X_mul, coeff_expand, hcc] at h
  have hcat2 (j : ℕ) : (catalan (j + 1) : ZMod 2) = if 2 ∣ j then (catalan (j / 2) : ZMod 2) else 0 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have key := hceq 2; rw [hfrob 2 (cz 2)] at key
    have h := congrArg (coeff (j + 1)) key
    rw [map_add, coeff_succ_mul_X, coeff_one, if_neg (by omega), add_zero, coeff_expand, hcc, hcc] at h
    exact h.symm
  constructor
  · intro n
    rw [hcf 2 n, show (10 : ZMod 2) = 0 by decide, zero_mul, zero_sub, ZMod.neg_eq_self_mod_two]
    induction n using Nat.strong_induction_on with | _ n ih =>
    rcases n with _ | j
    · exact ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by simp⟩
    · rw [hcat2 j]
      by_cases hj : 2 ∣ j
      · rw [if_pos hj, ih (j / 2) (by omega)]
        obtain ⟨i, rfl⟩ := hj; rw [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
        exact ⟨fun ⟨k, hk⟩ => ⟨k + 1, by rw [pow_succ]; omega⟩,
          fun ⟨k, hk⟩ => by cases k with | zero => simp at hk | succ k' => rw [pow_succ] at hk; exact ⟨k', by omega⟩⟩
      · rw [if_neg hj]
        exact ⟨fun h => absurd h (by decide),
          fun ⟨k, hk⟩ => by cases k with | zero => simp at hk | succ k' => rw [pow_succ] at hk; omega⟩
  · intro n
    have h10 : (10 : ZMod 3) = 1 := by decide
    refine ⟨?_, ?_, ?_⟩
    · rw [hcf 3 (3 * n + 1), h10, one_mul]
      simpa [Nat.mul_div_cancel_left _ (by norm_num : 0 < 3)] using hcat3 (3 * n)
    · rw [hcf 3 (3 * n), h10, one_mul]
      rcases n with _ | m
      · simp
      · have h := hcat3 (3 * m + 2); rw [if_neg (by omega)] at h
        rwa [show 3 * (m + 1) + 1 = 3 * m + 2 + 2 by ring, show 3 * (m + 1) = 3 * m + 2 + 1 by ring]
    · rw [hcf 3 (3 * n + 2), h10, one_mul]
      have h := hcat3 (3 * n + 1); rwa [if_neg (by omega)] at h
