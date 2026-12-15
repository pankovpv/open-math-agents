import OMAStatements.S_oeis_a213248

open PowerSeries OMA.S_oeis_a213248

theorem OMA.solution : type_of% @OMA.S_oeis_a213248.main := by
  have hcp n (hn : n ≠ 0) : a n = (2 ^ n - 1) / Nat.gcd (2 ^ n - 1) 13 := by
    classical
    let e : {x : GaloisField 2 n // x ≠ 0 ∧ ∃ y : GaloisField 2 n, y ^ 13 = x} ≃
        (powMonoidHom 13 : (GaloisField 2 n)ˣ →* (GaloisField 2 n)ˣ).range :=
      ⟨fun x => ⟨Units.mk0 x.1 x.2.1, let ⟨y, hy⟩ := x.2.2;
          ⟨Units.mk0 y (by rintro rfl; exact x.2.1 (by simpa using hy.symm)), Units.ext (by simp [hy])⟩⟩,
        fun u => ⟨u.1, u.1.ne_zero, let ⟨v, hv⟩ := u.2; ⟨v, by rw [← hv]; simp⟩⟩,
        fun _ => by ext; simp, fun _ => by ext; simp⟩
    rw [a, Nat.card_congr e, IsCyclic.card_powMonoidHom_range, Nat.card_units, GaloisField.card 2 n hn]
  have hrc n (hn : 24 < n) : (a n : ℤ) = 4097 * a (n - 12) - 4096 * a (n - 24) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 24 := ⟨n - 24, by omega⟩
    rw [show m + 24 - 12 = m + 12 by omega, show m + 24 - 24 = m by omega]
    have hgp k : Nat.gcd (2 ^ (k + 12) - 1) 13 = Nat.gcd (2 ^ k - 1) 13 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [show 2 ^ (k + 12) - 1 = 2 ^ k - 1 + 2 ^ k * 315 * 13 by rw [pow_add]; norm_num; omega, Nat.gcd_add_mul_right_left]
    have hma k (hk : k ≠ 0) : ((Nat.gcd (2 ^ k - 1) 13 : ℕ) : ℤ) * a k = 2 ^ k - 1 := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [hcp k hk, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]; push_cast [Nat.cast_sub h1]; ring
    have g1 := hgp m; have g2 := hgp (m + 12); rw [show m + 12 + 12 = m + 24 by omega] at g2
    have h0 := hma m (by omega); have h1 := hma (m + 12) (by omega); have h2 := hma (m + 24) (by omega)
    rw [g2, g1] at h2; rw [g1] at h1
    have hg : ((Nat.gcd (2 ^ m - 1) 13 : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast (Nat.gcd_pos_of_pos_right (2 ^ m - 1) (show 0 < 13 by norm_num)).ne'
    apply mul_left_cancel₀ hg
    rw [h2, mul_sub, mul_left_comm, h1, mul_left_comm, h0, pow_add, pow_add]; ring
  refine ⟨hrc, ?_⟩
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  let F : ℚ⟦X⟧ := mk fun n => if n = 0 then (0 : ℚ) else a n
  change F * _ = _
  rw [show F * (4096 * X ^ 24 - 4097 * X ^ 12 + 1) = F - C (4097 : ℚ) * (X ^ 12 * F) + C (4096 : ℚ) * (X ^ 24 * F) by
      simp only [map_ofNat]; ring,
    show (X * (2048 * X ^ 22 + 3072 * X ^ 21 + 3584 * X ^ 20 + 3840 * X ^ 19 + 3968 * X ^ 18 + 4032 * X ^ 17 + 4064 * X ^ 16 + 4080 * X ^ 15 + 4088 * X ^ 14 + 4092 * X ^ 13 + 4094 * X ^ 12 + 315 * X ^ 11 + 2047 * X ^ 10 + 1023 * X ^ 9 + 511 * X ^ 8 + 255 * X ^ 7 + 127 * X ^ 6 + 63 * X ^ 5 + 31 * X ^ 4 + 15 * X ^ 3 + 7 * X ^ 2 + 3 * X + 1) : ℚ⟦X⟧) =
      X ^ 1 + C 3 * X ^ 2 + C 7 * X ^ 3 + C 15 * X ^ 4 + C 31 * X ^ 5 + C 63 * X ^ 6 + C 127 * X ^ 7 + C 255 * X ^ 8 + C 511 * X ^ 9 + C 1023 * X ^ 10 + C 2047 * X ^ 11 + C 315 * X ^ 12 + C 4094 * X ^ 13 + C 4092 * X ^ 14 + C 4088 * X ^ 15 + C 4080 * X ^ 16 + C 4064 * X ^ 17 + C 4032 * X ^ 18 + C 3968 * X ^ 19 + C 3840 * X ^ 20 + C 3584 * X ^ 21 + C 3072 * X ^ 22 + C 2048 * X ^ 23 by
      simp only [map_ofNat]; ring]
  ext n
  simp only [F, map_add, map_sub, coeff_C_mul, coeff_mk, coeff_X_pow_mul', coeff_X_pow]
  by_cases hn : n ≤ 24
  · interval_cases n <;> norm_num [hcp]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 25 := ⟨n - 25, by omega⟩
    have h := hrc (m + 25) (by omega)
    rw [show m + 25 - 12 = m + 13 by omega, show m + 25 - 24 = m + 1 by omega] at h
    have hq : (a (m + 25) : ℚ) = 4097 * a (m + 13) - 4096 * a (m + 1) := by exact_mod_cast h
    simp [hq]
