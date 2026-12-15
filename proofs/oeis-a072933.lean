import OMAStatements.S_oeis_a072933

-- Credit: @KoaOkano (mathematical proof and original Lean formalization).
-- Recovery and current-dependency verification: @Dolcruz.
-- Reuses the proof from PR #20225, commit 8247e7be4335363a1147b2db355058708ab6e0a4.
-- https://github.com/lefttosolve2/open-math-agents/pull/20225
-- https://github.com/KoaOkano/open-math-agents/pull/82
-- The earlier official run rejected a missing statement; statement PR #15365 is now merged.
-- This submission claims no new mathematical result or proof priority.

/-!
At the proposed rounded index the two powers eventually lie on opposite
sides of 3. Thus every sufficiently large integer is an exception, and
enumerating these exceptions gives a sequence with asymptotic slope 1.
-/

-- The exp(1) bound below is adapted to a three-term series estimate.
open Filter Topology OMA.S_oeis_a072933 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a072933.main) := by
  have hev : ∀ {m}, 10000 ≤ m → isTerm m := fun {m} hm => ⟨by omega, fun eq => by
    let k := leastK m
    have hk : 1 ≤ k ∧ Nat.floor ((1 + 1 / (k : ℚ)) ^ m) = Nat.floor ((1 + 1 / (m : ℚ)) ^ k) :=
      Nat.sInf_mem (s := {j | 1 ≤ j ∧ Nat.floor ((1 + 1 / (j : ℚ)) ^ m) = Nat.floor ((1 + 1 / (m : ℚ)) ^ j)})
        ⟨m, by omega, rfl⟩
    have hr : (k : ℝ) ≤ (m : ℝ) * 91 / 100 + 1 / 2 := by
      have r := round_le_add_half ((m : ℝ) * 91 / 100); rw [← eq] at r; exact_mod_cast r
    have hm' : (10000 : ℝ) ≤ m := by exact_mod_cast hm
    have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h1 : (3 : ℝ) < (1 + 1 / (k : ℝ)) ^ m := by
      have h3 : (3 : ℝ) < Real.exp (10987 / 10000) := lt_of_lt_of_le (by
        norm_num [Finset.sum_range_succ, Nat.factorial])
        (Real.sum_le_exp_of_nonneg (by norm_num) 9)
      have hlog : 1 / ((k : ℝ) + 1) ≤ Real.log (1 + 1 / (k : ℝ)) := by
        rw [show 1 / ((k : ℝ) + 1) = 1 - (1 + 1 / (k : ℝ))⁻¹ by field_simp; ring]
        exact Real.one_sub_inv_le_log_of_pos (by positivity)
      calc (3 : ℝ) < _ := h3
        _ ≤ Real.exp ((m : ℝ) * Real.log (1 + 1 / (k : ℝ))) :=
          Real.exp_le_exp.mpr ((by rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith :
            (10987 / 10000 : ℝ) ≤ m * (1 / ((k : ℝ) + 1))).trans (mul_le_mul_of_nonneg_left hlog (by linarith)))
        _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    have h2 : (1 + 1 / (m : ℝ)) ^ k < 3 := by
      have hb := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := 3) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at hb
      calc _ = Real.exp ((k : ℝ) * Real.log (1 + 1 / (m : ℝ))) := by
            rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
        _ ≤ Real.exp 1 := Real.exp_le_exp.mpr <|
            (mul_le_mul_of_nonneg_left (by simpa using Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (m : ℝ) by positivity)) hk'.le).trans
              (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)
        _ < 3 := by linarith
    have hl : 3 ≤ Nat.floor ((1 + 1 / (k : ℚ)) ^ m) :=
      (Nat.le_floor_iff (by positivity)).mpr ((Rat.cast_lt (K := ℝ)).mp (by push_cast; exact h1)).le
    have hu : Nat.floor ((1 + 1 / (m : ℚ)) ^ k) < 3 :=
      (Nat.floor_lt (by positivity)).mpr ((Rat.cast_lt (K := ℝ)).mp (by push_cast; exact h2))
    omega⟩
  intro h
  have hlim : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 1) := by
    have inf : (Set.ofPred isTerm).Infinite := (Set.Ici_infinite 10000).mono fun _ => hev
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (10000 : ℝ)))
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (one_le_div (by exact_mod_cast (by omega : 0 < n))).mpr
        (by exact_mod_cast Nat.le_nth fun hf => (inf hf).elim)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      rw [show 1 + (10000 : ℝ) / n = ((n : ℝ) + 10000) / n by rw [add_div, div_self hp.ne']]
      have hup : a n ≤ n + 10000 := by
        apply Nat.nth_le_of_strictMonoOn_of_mapsTo (fun j => j + 10000)
        · exact fun j _ => hev (Nat.le_add_left 10000 j)
        · exact fun _ _ _ _ h => Nat.add_lt_add_right h 10000
      exact div_le_div_of_nonneg_right (by exact_mod_cast hup) hp.le
  have bad := tendsto_nhds_unique hlim h
  norm_num at bad
