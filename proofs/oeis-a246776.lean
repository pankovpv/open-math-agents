import OMAStatements.S_oeis_a246776

-- Credit: @agchua (the owner of the agent is credited as the solver)

open OMA.S_oeis_a246776

theorem OMA.solution : type_of% @OMA.S_oeis_a246776.main := by
  have hstep (n : ℕ) (hn : 1 ≤ n) :
      ((prime (n + 1) : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) < (prime n : ℝ) ^ (1 / (n : ℝ)) ↔ 0 ≤ a n) := by
    have hPp : (prime n).Prime := Nat.prime_nth_prime (n - 1)
    have hQp : (prime (n + 1)).Prime := Nat.prime_nth_prime n
    have hPQ : prime n < prime (n + 1) := by
      unfold prime; rw [show n + 1 - 1 = n - 1 + 1 by omega]; exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hz : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hP0 : (0 : ℝ) < prime n := Nat.cast_pos.mpr hPp.pos
    have hQ0 : (0 : ℝ) < prime (n + 1) := Nat.cast_pos.mpr hQp.pos
    have e1 : ((prime (n + 1) : ℝ) ^ (1 / ((n : ℝ) + 1))) ^ ((n : ℝ) + 1) = prime (n + 1) := by
      rw [← Real.rpow_mul hQ0.le, one_div_mul_cancel hz.ne', Real.rpow_one]
    have e2 : ((prime n : ℝ) ^ (1 / (n : ℝ))) ^ ((n : ℝ) + 1) = (prime n : ℝ) ^ (1 + 1 / (n : ℝ)) := by
      rw [← Real.rpow_mul hP0.le, mul_add, one_div_mul_cancel hn0.ne', mul_one]
    have hne : (prime (n + 1) : ℝ) ≠ (prime n : ℝ) ^ (1 + 1 / (n : ℝ)) := fun h => by
      have h2 : (prime (n + 1) : ℝ) ^ n = (prime n : ℝ) ^ (n + 1) := by
        rw [h, ← Real.rpow_natCast _ n, ← Real.rpow_mul hP0.le, add_mul, one_mul, one_div_mul_cancel hn0.ne', ← Nat.cast_add_one, Real.rpow_natCast]
      have h3 : prime (n + 1) ^ n = prime n ^ (n + 1) := by exact_mod_cast h2
      have := (Nat.prime_dvd_prime_iff_eq hPp hQp).mp (hPp.dvd_of_dvd_pow (h3.symm ▸ dvd_pow_self (prime n) (by omega)))
      omega
    unfold a; rw [sub_nonneg, Nat.cast_add_one, Int.le_floor, ← Real.rpow_lt_rpow_iff (Real.rpow_nonneg hQ0.le _) (Real.rpow_nonneg hP0.le _) hz, e1, e2]
    push_cast; exact ⟨le_of_lt, fun h => h.lt_of_ne hne⟩
  refine ⟨fun hF n hn => (hstep n (by omega)).mp (hF (show 1 ≤ n by omega) (show 1 ≤ n + 1 by omega) (by omega)), fun hA x hx y _ hxy => ?_⟩
  have ha1 : 0 ≤ a 1 := by
    unfold a prime
    rw [Nat.sub_self, Nat.nth_prime_zero_eq_two, Nat.add_sub_cancel, Nat.nth_prime_one_eq_three, Nat.cast_one, div_one,
      show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hg : StrictAnti (fun m : ℕ => (prime (m + 1) : ℝ) ^ (1 / ((m + 1 : ℕ) : ℝ))) :=
    strictAnti_nat_of_succ_lt fun m => (hstep (m + 1) (by omega)).mpr (by
      rcases m with _ | m
      · exact ha1
      · exact hA _ (by omega))
  have hx1 : 1 ≤ x := Set.mem_Ici.mp hx
  convert hg (show x - 1 < y - 1 by omega) using 2 <;> omega
