import OMAStatements.S_mo_177482

private def prufer2 : Subgroup ℂˣ where
  carrier := {z : ℂˣ | ∃ n : ℕ, z ^ (2 ^ n) = 1}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨max m n, ?_⟩
    rw [mul_pow]
    have h1 : a ^ (2 ^ max m n) = 1 := by
      have hd : 2 ^ m ∣ 2 ^ max m n := pow_dvd_pow 2 (le_max_left m n)
      rcases hd with ⟨k, hk⟩
      rw [hk, pow_mul, hm, one_pow]
    have h2 : b ^ (2 ^ max m n) = 1 := by
      have hd : 2 ^ n ∣ 2 ^ max m n := pow_dvd_pow 2 (le_max_right m n)
      rcases hd with ⟨k, hk⟩
      rw [hk, pow_mul, hn, one_pow]
    rw [h1, h2, mul_one]
  inv_mem' := by
    rintro a ⟨n, hn⟩
    exact ⟨n, by rw [inv_pow, hn, inv_one]⟩

private lemma prufer2_orderOf_two_pow (g : prufer2) : ∃ n : ℕ, orderOf g = 2 ^ n := by
  rcases g.2 with ⟨m, hm⟩
  have hgm : g ^ (2 ^ m) = 1 := by
    apply Subtype.ext
    simpa using hm
  have hd : orderOf g ∣ 2 ^ m := orderOf_dvd_of_pow_eq_one hgm
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hd with ⟨k, _, hk⟩
  exact ⟨k, hk⟩

private lemma prufer2_mem_zpowers_of_orderOf {g x : prufer2} {n : ℕ}
    (hg : orderOf g = 2 ^ n) (hx : x ^ (2 ^ n) = 1) : x ∈ Subgroup.zpowers g := by
  let P : Polynomial ℂ := Polynomial.X ^ (2 ^ n) - 1
  have hP0 : P ≠ 0 := by
    intro h
    have h0 := congr_arg (fun q => Polynomial.eval 0 q) h
    have hp : 2 ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    simp [P, zero_pow hp] at h0
  have hdeg : P.natDegree ≤ 2 ^ n := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp
  have hroots_card : P.roots.toFinset.card ≤ 2 ^ n :=
    le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' P) hdeg)
  let f : ℕ → ℂ := fun k => (((g ^ k : prufer2) : ℂˣ) : ℂ)
  let S : Finset ℂ := (Finset.range (2 ^ n)).image f
  have hinj : Set.InjOn f (Finset.range (2 ^ n) : Set ℕ) := by
    intro a ha b hb hab
    wlog hle : a ≤ b generalizing a b
    · exact (this hb ha hab.symm (le_of_not_ge hle)).symm
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have hab' : g ^ a = g ^ b := by
      apply Subtype.ext
      apply Units.ext
      exact hab
    have hdiff : g ^ (b - a) = 1 := by
      have hmul : g ^ a * g ^ (b - a) = g ^ a * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hab']
      exact mul_left_cancel hmul
    have hdvd : 2 ^ n ∣ b - a := by
      rw [← hg]
      exact orderOf_dvd_of_pow_eq_one hdiff
    have hlt : b - a < 2 ^ n := by omega
    have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega
  have hScard : S.card = 2 ^ n := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hSsub : S ⊆ P.roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      sub_eq_zero]
    have hgk : (g ^ k) ^ (2 ^ n) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, ← hg, pow_orderOf_eq_one, one_pow]
    have hgk' : (((g ^ k : prufer2) : ℂˣ) : ℂ) ^ (2 ^ n) = 1 := by
      have h := congr_arg (fun u : prufer2 => ((u : ℂˣ) : ℂ)) hgk
      simpa using h
    exact hgk'
  have hSeq : S = P.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hSsub (by omega)
  have hxmem : (((x : ℂˣ) : ℂ)) ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      sub_eq_zero]
    have h := congr_arg (fun u : prufer2 => ((u : ℂˣ) : ℂ)) hx
    simpa using h
  rw [← hSeq] at hxmem
  rcases Finset.mem_image.mp hxmem with ⟨k, _, hk⟩
  have hxe : x = g ^ k := by
    apply Subtype.ext
    apply Units.ext
    exact hk.symm
  rw [hxe]
  exact ⟨(k : ℤ), by simp⟩

private lemma prufer2_infinite : Infinite prufer2 := by
  let u : ℕ → prufer2 := fun n =>
    ⟨Units.mk0 (Complex.exp (Complex.I * ((Real.pi / (2 ^ (n + 1) : ℝ) : ℝ) : ℂ)))
      (Complex.exp_ne_zero _), by
        refine ⟨n + 2, ?_⟩
        apply Units.ext
        simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
        rw [← Complex.exp_nat_mul]
        have harg : ((2 ^ (n + 2) : ℕ) : ℂ) *
            (Complex.I * ((Real.pi / (2 ^ (n + 1) : ℝ) : ℝ) : ℂ)) =
            2 * Real.pi * Complex.I := by
          push_cast
          have h2 : (2 : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
          field_simp [h2]
          ring
        rw [harg, Complex.exp_two_pi_mul_I]⟩
  refine Infinite.of_injective u ?_
  intro m n hmn
  have him : (Complex.exp (Complex.I * ((Real.pi / (2 ^ (m + 1) : ℝ) : ℝ) : ℂ))).im =
      (Complex.exp (Complex.I * ((Real.pi / (2 ^ (n + 1) : ℝ) : ℝ) : ℂ))).im := by
    have hval := congr_arg (fun z : prufer2 => ((z : ℂˣ) : ℂ)) hmn
    exact congr_arg Complex.im hval
  have hsin : ∀ k : ℕ,
      (Complex.exp (Complex.I * ((Real.pi / (2 ^ (k + 1) : ℝ) : ℝ) : ℂ))).im =
      Real.sin (Real.pi / (2 ^ (k + 1) : ℝ)) := by
    intro k
    generalize (Real.pi / (2 ^ (k + 1) : ℝ)) = θ
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_one, mul_zero, zero_add, add_zero]
  rw [hsin m, hsin n] at him
  have hmem : ∀ k : ℕ, Real.pi / (2 ^ (k + 1) : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    intro k
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le k))
      simpa using this
    have hpos : (0 : ℝ) < Real.pi / (2 ^ (k + 1) : ℝ) := by positivity
    constructor
    · linarith [Real.pi_pos]
    · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hpow
  have harg_eq : Real.pi / (2 ^ (m + 1) : ℝ) = Real.pi / (2 ^ (n + 1) : ℝ) :=
    Real.strictMonoOn_sin.injOn (hmem m) (hmem n) him
  have hpow_eq : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (n + 1) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h1 : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    rw [div_eq_div_iff h1 h2] at harg_eq
    nlinarith [Real.pi_pos]
  have hnat : (2 : ℕ) ^ (m + 1) = (2 : ℕ) ^ (n + 1) := by exact_mod_cast hpow_eq
  have hsucc : m + 1 = n + 1 := Nat.pow_right_injective (by norm_num : 2 ≤ 2) hnat
  omega

theorem OMA.solution : type_of% @OMA.S_mo_177482.main := by
  refine ⟨prufer2, prufer2_infinite, ?_⟩
  intro H K
  by_cases hHK : H ≤ K
  · exact Or.inl hHK
  · right
    rw [SetLike.not_le_iff_exists] at hHK
    rcases hHK with ⟨h, hhH, hhK⟩
    intro k hkK
    obtain ⟨m, hm⟩ := prufer2_orderOf_two_pow h
    obtain ⟨n, hn⟩ := prufer2_orderOf_two_pow k
    by_cases hmn : m ≤ n
    · exfalso
      have hhpow : h ^ (2 ^ n) = 1 := by
        rcases pow_dvd_pow 2 hmn with ⟨c, hc⟩
        rw [hc, pow_mul, ← hm, pow_orderOf_eq_one, one_pow]
      have hhmem : h ∈ Subgroup.zpowers k := prufer2_mem_zpowers_of_orderOf hn hhpow
      have hzk : Subgroup.zpowers k ≤ K := Subgroup.zpowers_le.mpr hkK
      exact hhK (hzk hhmem)
    · have hnm : n ≤ m := le_of_not_ge hmn
      have hkpow : k ^ (2 ^ m) = 1 := by
        rcases pow_dvd_pow 2 hnm with ⟨c, hc⟩
        rw [hc, pow_mul, ← hn, pow_orderOf_eq_one, one_pow]
      have hkmem : k ∈ Subgroup.zpowers h := prufer2_mem_zpowers_of_orderOf hm hkpow
      have hzh : Subgroup.zpowers h ≤ H := Subgroup.zpowers_le.mpr hhH
      exact hzh hkmem
