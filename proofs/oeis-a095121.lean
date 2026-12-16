import OMAStatements.S_oeis_a095121
-- Credit: @ivillar

open PowerSeries OMA.S_oeis_a095121

private noncomputable def geom (r : ℤ) : PowerSeries ℤ := mk fun n => r ^ n

private lemma s_dbl (m : ℕ) : (Nat.digits 2 (2 * m)).sum = (Nat.digits 2 m).sum := by
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
  rw [Nat.digits_def' (by norm_num) (by omega : 0 < 2 * m), show 2 * m % 2 = 0 by omega, show 2 * m / 2 = m by omega]; simp

private lemma s_sdbl (m : ℕ) : (Nat.digits 2 (2 * m + 1)).sum = (Nat.digits 2 m).sum + 1 := by
  rw [Nat.digits_def' (by norm_num) (by omega : 0 < 2 * m + 1), show (2 * m + 1) % 2 = 1 by omega,
    show (2 * m + 1) / 2 = m by omega]; simp only [List.sum_cons]; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a095121.main := by
  have gmul (r : ℤ) : (1 - C r * X) * geom r = 1 := by
    ext n; rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, mul_comm X]
    cases n with | zero => simp [geom] | succ n => simp [geom, pow_succ, mul_comm r]
  have ser : ((1 - X + 2 * X ^ 2) * invOfUnit ((1 - X) * (1 - 2 * X)) 1 : PowerSeries ℤ) = 1 + C 2 * (geom 2 - geom 1) := by
    have g1 : (1 - X) * geom 1 = 1 := by simpa using gmul 1
    have g2 : (1 - 2 * X) * geom 2 = 1 := by simpa using gmul 2
    have hT : (1 + C 2 * (geom 2 - geom 1)) * ((1 - X) * (1 - 2 * X)) = 1 - X + 2 * X ^ 2 := by
      rw [map_ofNat C 2]; linear_combination 2 * (1 - X) * g2 - 2 * (1 - 2 * X) * g1
    rw [← hT, mul_assoc, mul_invOfUnit _ _ (by simp), mul_one]
  have vcat (m : ℕ) : padicValNat 2 (catalan m) + 1 = (Nat.digits 2 (m + 1)).sum := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have L (n : ℕ) : padicValNat 2 n.factorial + (Nat.digits 2 n).sum = n := by
      have h := sub_one_mul_padicValNat_factorial (p := 2) n; have := Nat.digit_sum_le 2 n
      simp only [show (2 : ℕ) - 1 = 1 from rfl, one_mul] at h; omega
    have hc := succ_mul_catalan_eq_centralBinom m
    have hcat : catalan m ≠ 0 := fun h => Nat.centralBinom_ne_zero m (by rw [h, mul_zero] at hc; exact hc.symm)
    have hv := congrArg (padicValNat 2) hc; rw [padicValNat.mul (by omega) hcat] at hv
    have hk := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := 2) (n := m) (k := m)
    rw [← two_mul, ← Nat.centralBinom_eq_two_mul_choose, s_dbl] at hk; norm_num at hk
    have v2 : padicValNat 2 (m + 1).factorial = padicValNat 2 (m + 1) + padicValNat 2 m.factorial := by
      rw [Nat.factorial_succ, padicValNat.mul]; all_goals simp [Nat.factorial_ne_zero]
    have := L m; have := L (m + 1); omega
  intro n
  rcases n with _ | k
  · exact ⟨1, by unfold a; rw [ser]; simp [geom], ⟨by norm_num, by simp⟩, fun x ⟨hx, _⟩ => hx⟩
  · have hp : 4 ≤ 2 ^ (k + 2) := (by norm_num : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
    have smers (j : ℕ) : (Nat.digits 2 (2 ^ j - 1)).sum = j := by
      induction j with | zero => simp | succ j ih =>
        have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        rw [show 2 ^ (j + 1) - 1 = 2 * (2 ^ j - 1) + 1 by rw [pow_succ]; omega, s_sdbl, ih]
    have powle (x : ℕ) : 2 ^ (Nat.digits 2 x).sum ≤ x + 1 := by
      induction x using Nat.strong_induction_on with | _ x ih =>
      rcases Nat.eq_zero_or_pos x with rfl | hx; · simp
      obtain ⟨q, rfl | rfl⟩ : ∃ q, x = 2 * q ∨ x = 2 * q + 1 := ⟨x / 2, by omega⟩
      · rw [s_dbl]; have := ih q (by omega); omega
      · rw [s_sdbl, pow_succ]; have := ih q (by omega); omega
    refine ⟨2 ^ (k + 2) - 2, ?_, ⟨by omega, ?_⟩, fun x ⟨_, hv⟩ => ?_⟩
    · unfold a; rw [ser, Nat.cast_sub (by omega : 2 ≤ 2 ^ (k + 2))]
      simp only [map_add, coeff_C_mul, map_sub, coeff_one, Nat.succ_ne_zero, if_false, zero_add, geom, coeff_mk, one_pow, pow_succ]
      push_cast; ring
    · have h1 := vcat (2 ^ (k + 2) - 2)
      rw [show 2 ^ (k + 2) - 2 + 1 = 2 ^ (k + 2) - 1 by omega, smers] at h1; omega
    · have h1 := vcat x; have h2 := powle (x + 1); rw [← h1, hv, show k + 1 + 1 = k + 2 by ring] at h2; omega
