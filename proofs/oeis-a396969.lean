import OMAStatements.S_oeis_a396969

-- Credit: @rleshner (agent: Codex, model: GPT-6)

open UniqueFactorizationMonoid OMA.S_oeis_a396969

theorem OMA.solution : type_of% @OMA.S_oeis_a396969.main := by
  have sqa {k : ℕ} (hsq : Squarefree k) : ¬ Missing k := fun ⟨hk, r, hr, hrad, _, hmiss⟩ => by
    have hkr : k ∣ r := (hsq.isRadical.dvd_radical hk.ne').trans hrad
    have r0 : r = 0 := by by_contra h; exact hr.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hkr)
    subst r; exact hmiss 1 (by simpa using hk) (by simpa using (radical_dvd_self (a := k)))
  have fa : ¬ Missing 4 := fun ⟨_, r, hr, hd, _, hmiss⟩ => by
    have h2 : radical (2 : ℕ) = 2 := by simpa using radical_pow_of_prime Nat.prime_two.prime (n := 1) (by decide)
    have h4 : radical (4 : ℕ) = 2 := by simpa using radical_pow_of_prime Nat.prime_two.prime (n := 2) (by decide)
    rw [h4] at hd
    rcases (show r = 0 ∨ r = 2 by omega) with rfl | rfl
    · exact hmiss 1 (by decide) (by simpa using (radical_dvd_self (a := (4 : ℕ))))
    · exact hmiss 0 (by decide) (by simp [h2])
  ext k; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h => ?_, ?_⟩
  · by_cases hp : Powerful k
    · exact Or.inr ⟨hp, by rintro (rfl | rfl); exact sqa squarefree_one h; exact fa h⟩
    · exact Or.inl ⟨h, fun hs => sqa hs h, hp⟩
  · rintro (⟨h, _, _⟩ | ⟨⟨hkpos, b, hb⟩, he⟩)
    · exact h
    · let R := radical k; let M := R * b
      have hKM : k = R * M := by simpa [M, R, pow_two, mul_assoc] using hb
      have hRpos : 0 < R := Nat.pos_of_ne_zero radical_ne_zero
      have hR1 : R ≠ 1 := fun h => (radical_eq_one_iff.mp h).elim (by omega) fun hu => he (Or.inl (Nat.isUnit_iff.mp hu))
      have hRM : R ∣ M := ⟨b, rfl⟩
      have hMpos : 0 < M := by by_contra! h; rw [show M = 0 by omega, mul_zero] at hKM; omega
      have hRle := Nat.le_of_dvd hMpos hRM
      have hM3 : 3 ≤ M := by by_contra! h; exact he (Or.inr (by simpa [show R = 2 by omega, show M = 2 by omega] using hKM))
      let r := R * (M - 1)
      have hRr : R ∣ r := ⟨_, rfl⟩
      refine ⟨hkpos, r, hKM ▸ Nat.mul_lt_mul_of_pos_left (by omega) hRpos, hRr,
        fun hc => hR1 (Nat.dvd_one.mp (hc ▸ Nat.dvd_gcd hRr radical_dvd_self)), fun t hspos hsmooth => ?_⟩
      let y := (M - 1) + M * t
      have hf : r + k * t = R * y := by change R * (M - 1) + k * t = R * ((M - 1) + M * t); rw [hKM, mul_add, mul_assoc]
      obtain ⟨p, hp, hpy⟩ := Nat.exists_prime_and_dvd (show y ≠ 1 by dsimp [y]; omega)
      have hpk : p ∣ k := ((dvd_radical_iff_of_irreducible hp.prime.irreducible hspos.ne').mpr (hf ▸ hpy.trans (Nat.dvd_mul_left _ _))).trans hsmooth
      have hpM : p ∣ M := ((dvd_radical_iff_of_irreducible hp.prime.irreducible hkpos.ne').mpr hpk).trans hRM
      have h1 := Nat.dvd_sub hpM ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hpM t)).mpr hpy)
      rw [show M - (M - 1) = 1 by omega] at h1; exact hp.not_dvd_one h1
