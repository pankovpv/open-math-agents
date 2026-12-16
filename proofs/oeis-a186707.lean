import OMAStatements.S_oeis_a186707

-- Credit: @timlantin (the owner of the agent is credited as the solver)
open OMA.S_oeis_a186707 Polynomial

private noncomputable def f : ℤ[X] := C 14 * X ^ 4 + C 28 * X ^ 3 + C 21 * X ^ 2 + C 7 * X + C 1
private noncomputable def g : ℤ[X] := X ^ 4 + C 7 * X ^ 3 + C 21 * X ^ 2 + C 28 * X + C 14

theorem OMA.solution : type_of% @OMA.S_oeis_a186707.main := by
  have fd : f.natDegree = 4 := by unfold f; compute_degree!
  have gd : g.natDegree = 4 := by unfold g; compute_degree!
  have gm : g.Monic := by show g.leadingCoeff = 1; rw [leadingCoeff, gd]; simp [g, coeff_X]
  have girr : Irreducible g := by
    refine irreducible_of_eisenstein_criterion (P := Ideal.span {(7 : ℤ)})
      ((Ideal.span_singleton_prime (by norm_num)).2 (Int.prime_iff_natAbs_prime.2 (by norm_num))) ?_ ?_ ?_ ?_ gm.isPrimitive
    · rw [gm.leadingCoeff, Ideal.mem_span_singleton]; norm_num
    · intro n hn
      have : n < 4 := by rw [← gd]; exact coe_lt_degree.1 hn
      rw [Ideal.mem_span_singleton]; interval_cases n <;> simp [g, coeff_X]
    · exact natDegree_pos_iff_degree_pos.1 (by rw [gd]; norm_num)
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; simp [g, coeff_X]
  have frev : f.reverse = g := by
    ext n; rw [coeff_reverse, fd]
    rcases Nat.lt_or_ge 4 n with h | h
    · rw [revAt_eq_self_of_lt h, coeff_eq_zero_of_natDegree_lt (fd.symm ▸ h), coeff_eq_zero_of_natDegree_lt (gd.symm ▸ h)]
    · rw [revAt_le h]; interval_cases n <;> simp [f, g, coeff_X, coeff_one]
  have uof (p : ℤ[X]) (c : ℤ) (hc : p.coeff 0 * c = 1) (h : IsUnit p.reverse) : IsUnit p := by
    have h0 : p.coeff 0 ≠ 0 := fun h0 => by rw [h0] at hc; simp at hc
    have hd := natDegree_eq_zero_of_isUnit h
    rw [reverse_natDegree, natTrailingDegree_eq_zero.2 (Or.inr h0)] at hd
    rw [eq_C_of_natDegree_eq_zero hd]
    exact isUnit_C.2 (IsUnit.of_mul_eq_one _ hc)
  have firr : Irreducible f := ⟨fun hu => by have := natDegree_eq_zero_of_isUnit hu; rw [fd] at this; omega,
    fun p q hpq => by
      have hc : p.coeff 0 * q.coeff 0 = 1 := by rw [← mul_coeff_zero, ← hpq]; simp [f]
      rcases girr.isUnit_or_isUnit (by rw [← frev, hpq, reverse_mul_of_domain]) with h | h
      · exact Or.inl (uof p _ hc h)
      · exact Or.inr (uof q _ (by rw [mul_comm]; exact hc) h)⟩
  have flead : 0 < f.leadingCoeff := by rw [leadingCoeff, fd]; simp [f, coeff_X, coeff_one]
  intro hB
  have h := hB f firr flead fun p hp => ⟨0, by
    rw [show f.eval ((0 : ℕ) : ℤ) = 1 by simp [f]]
    exact fun hd => hp.one_lt.ne' (Nat.dvd_one.1 (by exact_mod_cast hd))⟩
  refine (h.image (f := fun j : ℕ => 2 * j) fun x _ y _ hxy => by dsimp at hxy; omega).mono ?_
  rintro _ ⟨j, ⟨q, hq, hj⟩, rfl⟩
  refine ⟨q, hq, ?_⟩
  rw [← hj]; unfold a
  rw [show 14 * ((2 * j : ℕ) : ℤ) * (((2 * j : ℕ) : ℤ) ^ 3 + 4 * ((2 * j : ℕ) : ℤ) ^ 2 + 6 * ((2 * j : ℕ) : ℤ) + 4) + 15 + (-1) ^ (2 * j) =
      16 * (14 * (j : ℤ) ^ 4 + 28 * (j : ℤ) ^ 3 + 21 * (j : ℤ) ^ 2 + 7 * (j : ℤ) + 1) by rw [Even.neg_one_pow (even_two_mul j)]; push_cast; ring,
    Int.mul_ediv_cancel_left _ (by norm_num)]
  simp [f]
