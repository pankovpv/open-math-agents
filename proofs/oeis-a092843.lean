import OMAStatements.S_oeis_a092843

open Finset Filter Topology Asymptotics OMA.S_oeis_a092843

private def bnd (n : ℕ) : ℝ := ∑ j ∈ Icc 1 n, ((n / j).totient : ℝ)

theorem OMA.solution : type_of% @OMA.S_oeis_a092843.main := by
  have esum (n : ℕ) : (∑ k ∈ Icc 1 n, (a k : ℝ)) + bnd n = (n : ℝ) * (n + 1) / 2 := by
    induction n with
    | zero => simp [bnd]
    | succ n ih =>
      let df (d : ℕ) : ℝ := (d.totient : ℝ) - (d - 1).totient
      have sdiff : ∑ d ∈ (n + 1).divisors, df d = ((n + 1 : ℕ) : ℝ) - a (n + 1) := by
        have h : a (n + 1) = ∑ d ∈ (n + 1).divisors, (d - 1).totient := by
          rw [a, sum_filter]; refine sum_congr rfl fun d _ => ?_
          by_cases hd : 1 < d
          · simp [hd]
          · simp [hd, Nat.sub_eq_zero_of_le (by omega : d ≤ 1)]
        dsimp only [df]; rw [sum_sub_distrib, h]; push_cast; congr 1; exact_mod_cast Nat.sum_totient (n + 1)
      have bstep : bnd (n + 1) - bnd n = (n + 1 : ℕ) - (a (n + 1) : ℝ) := by
        have old : (∑ j ∈ Icc 1 (n + 1), ((n / j).totient : ℝ)) = bnd n := by
          rw [sum_Icc_succ_top (by omega)]; simp [bnd, Nat.div_eq_of_lt (Nat.lt_succ_self n)]
        have ds : (Icc 1 (n + 1)).filter (· ∣ n + 1) = (n + 1).divisors := by
          ext j; simp only [mem_filter, mem_Icc, Nat.mem_divisors]
          exact ⟨fun ⟨_, h⟩ => ⟨h, by omega⟩, fun ⟨h, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos h (Nat.succ_pos n), Nat.le_of_dvd (Nat.succ_pos n) h⟩, h⟩⟩
        rw [← sdiff, ← Nat.sum_div_divisors (n + 1) df, ← ds, sum_filter, ← old]; unfold bnd; rw [← sum_sub_distrib]
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : j ∣ n + 1
        · simp [hj, df, Nat.succ_div_of_dvd hj]
        · simp [hj, Nat.succ_div_of_not_dvd hj]
      rw [sum_Icc_succ_top (by omega)]; push_cast at bstep ⊢; linarith
  have bbd (n : ℕ) : bnd n ≤ (n : ℝ) * (1 + Real.log n) := by
    have isum : ∀ m : ℕ, ∑ j ∈ Icc 1 m, (j : ℝ)⁻¹ = (harmonic m : ℝ) := fun m => by
      induction m with | zero => simp | succ m ih => rw [sum_Icc_succ_top (by omega), ih, harmonic_succ]; push_cast; rfl
    calc bnd n ≤ ∑ j ∈ Icc 1 n, (n : ℝ) * (j : ℝ)⁻¹ := sum_le_sum fun j _ => by
          rw [← div_eq_mul_inv]; exact (show (((n / j).totient : ℕ) : ℝ) ≤ (n / j : ℕ) by exact_mod_cast Nat.totient_le _).trans Nat.cast_div_le
      _ = (n : ℝ) * (harmonic n : ℝ) := by rw [← mul_sum, isum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (by positivity)
  have neg : Tendsto (fun n : ℕ => bnd n / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (sum_nonneg fun _ _ => by positivity) (sq_nonneg _)) ?_
      (by simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).add (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    calc _ ≤ (n : ℝ) * (1 + Real.log n) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right (bbd n) (sq_nonneg _)
      _ = _ := by field_simp
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  · have ht : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ) - 2 * (bnd n / (n : ℝ) ^ 2)) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).sub (neg.const_mul 2)
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have := esum n
    change _ = (∑ k ∈ Icc 1 n, (a k : ℝ)) / ((n : ℝ) ^ 2 / 2); field_simp; nlinarith
