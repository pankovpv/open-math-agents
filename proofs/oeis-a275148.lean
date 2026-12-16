import OMAStatements.S_oeis_a275148
-- AI-assisted (Claude). Credit @timlantin.

open OMA.S_oeis_a275148 Polynomial

theorem OMA.solution : type_of% @OMA.S_oeis_a275148.main := fun hB => by
  classical
  have exP (n : ℕ) (hn : 1 ≤ n) : ∃ k, 1 ≤ k ∧ (n + k ^ 2).Prime := by
    have hm : (X ^ 2 + C (n : ℤ) : ℤ[X]).Monic := monic_X_pow_add_C _ (by norm_num)
    have hd : (X ^ 2 + C (n : ℤ) : ℤ[X]).natDegree = 2 := natDegree_X_pow_add_C
    have hirr : Irreducible (X ^ 2 + C (n : ℤ) : ℤ[X]) := by
      rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega), Multiset.eq_zero_iff_forall_notMem]
      intro x hx; rw [mem_roots hm.ne_zero] at hx; simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_C] at hx
      nlinarith [sq_nonneg x, show (1 : ℤ) ≤ n by exact_mod_cast hn]
    have hinf := hB _ hirr (by rw [hm.leadingCoeff]; norm_num) fun p hp => by
      by_cases h : (p : ℤ) ∣ n
      · refine ⟨1, fun h2 => ?_⟩
        simp only [eval_add, eval_pow, eval_X, eval_C] at h2
        have h3 : (p : ℤ) ∣ 1 := by simpa [show (1 : ℤ) ^ 2 + n - n = 1 by ring] using dvd_sub h2 h
        exact hp.one_lt.ne' (Nat.dvd_one.mp (by exact_mod_cast h3))
      · exact ⟨0, by simpa using h⟩
    obtain ⟨x, hx, hx0⟩ := hinf.exists_gt 0
    refine ⟨x, hx0, Nat.prime_iff_prime_int.2 ?_⟩
    simpa [show ((n + x ^ 2 : ℕ) : ℤ) = (x : ℤ) ^ 2 + n by push_cast; ring] using hx
  refine ⟨exP, Set.infinite_of_forall_exists_gt fun N => ?_⟩
  let V := (Finset.range (N + 1)).sup A085099
  have hP : ∃ m, 1 ≤ m ∧ V < A085099 m := by
    have hA : 0 < V.factorial ^ 2 := pow_pos V.factorial_pos 2
    let n := V.factorial ^ 2 * (V.factorial ^ 2 + 2)
    have hn : 1 ≤ n := Nat.mul_pos hA (by omega)
    have hmem : A085099 n ∈ {k | 1 ≤ k ∧ (n + k ^ 2).Prime} := Nat.sInf_mem (exP n hn)
    refine ⟨n, hn, ?_⟩
    by_contra hle; obtain ⟨hk1, hkp⟩ := hmem; dsimp [n] at hkp
    rcases Nat.lt_or_ge (A085099 n) 2 with hlt | hge
    · rw [show A085099 n = 1 by omega, show V.factorial ^ 2 * (V.factorial ^ 2 + 2) + 1 ^ 2 =
        (V.factorial ^ 2 + 1) * (V.factorial ^ 2 + 1) by ring] at hkp
      exact Nat.not_prime_mul (by omega) (by omega) hkp
    · obtain ⟨c, hc⟩ := pow_dvd_pow_of_dvd (Nat.dvd_factorial (by omega) (show A085099 n ≤ V by omega)) 2
      have hc0 : 0 < c := by
        rcases Nat.eq_zero_or_pos c with rfl | h
        · omega
        · exact h
      rw [show V.factorial ^ 2 * (V.factorial ^ 2 + 2) + A085099 n ^ 2 =
        A085099 n ^ 2 * (c * (V.factorial ^ 2 + 2) + 1) by rw [hc]; ring] at hkp
      have := Nat.one_lt_pow (by norm_num : 2 ≠ 0) (by omega : 1 < A085099 n)
      have := Nat.mul_pos hc0 (by omega : 0 < V.factorial ^ 2 + 2)
      exact Nat.not_prime_mul (by omega) (by omega) hkp
  refine ⟨Nat.find hP, ⟨(Nat.find_spec hP).1, fun j hj1 hjm => ?_⟩, ?_⟩
  · have hnot := Nat.find_min hP hjm; have := (Nat.find_spec hP).2
    have : A085099 j ≤ V := by by_contra hc; exact hnot ⟨hj1, by omega⟩
    omega
  · by_contra hle; have := Finset.le_sup (f := A085099) (Finset.mem_range.mpr (by omega : Nat.find hP < N + 1))
    have := (Nat.find_spec hP).2; omega
