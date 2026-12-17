import OMAStatements.S_oeis_a251743
open PowerSeries OMA.S_oeis_a251743

private lemma key (n : ℕ) : 3 * a n + 5 = 3 * 2 ^ n + 2 * 4 ^ n := by
  induction n with
  | zero => simp [a]
  | succ n ih =>
    have hc : Nat.choose (2 ^ (n + 1)) 2 + 2 ^ n = 2 ^ n * 2 ^ (n + 1) := by
      rw [Nat.choose_two_right, show 2 ^ (n + 1) = 2 * 2 ^ n by ring, Nat.mul_assoc,
        Nat.mul_div_cancel_left _ (by decide)]
      obtain ⟨t, ht⟩ : ∃ t, 2 ^ n = t + 1 := ⟨2 ^ n - 1, by have := Nat.one_le_two_pow (n := n); omega⟩
      rw [ht, show 2 * (t + 1) - 1 = 2 * t + 1 by omega]; ring
    have e : a (n + 1) = a n + (2 ^ (n + 1) + Nat.choose (2 ^ (n + 1)) 2) := by
      unfold a; rw [Finset.sum_Icc_succ_top (by omega)]
    have h1 : (2 : ℕ) ^ (n + 1) = 2 * 2 ^ n := by ring
    have h2 : (4 : ℕ) ^ (n + 1) = 4 * 4 ^ n := by ring
    have h3 : (4 : ℕ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    rw [e, h2]; rw [h1] at hc ⊢; rw [h3] at ih ⊢; nlinarith

theorem OMA.solution : type_of% @OMA.S_oeis_a251743.main := by
  have gform (n : ℕ) : (a n : ℚ) = (3 * 2 ^ n + 2 * 4 ^ n - 5) / 3 := by
    have : (3 * a n + 5 : ℚ) = 3 * 2 ^ n + 2 * 4 ^ n := by exact_mod_cast key n
    linarith
  refine ⟨fun n _ => by rw [gform, show (2 : ℚ) ^ (1 + 2 * n) = 2 * 4 ^ n by rw [pow_add, pow_mul]; norm_num],
    fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have z (k : ℕ) : (3 * a k + 5 : ℤ) = 3 * 2 ^ k + 2 * 4 ^ k := by exact_mod_cast key k
    have := z m; have := z (m + 1); have := z (m + 2); have := z (m + 3); have := z (m + 4)
    simp only [Nat.reduceSubDiff, pow_succ] at *; linarith
  · have cG (m : ℕ) : coeff m G = (3 * 2 ^ m + 2 * 4 ^ m - 5) / 3 := by
      rw [G, coeff_mk]; split_ifs with h
      · subst h; norm_num
      · exact gform m
    rw [show G * ((X - 1) * (2 * X - 1) * (4 * X - 1)) =
          C 8 * (G * X ^ 3) - C 14 * (G * X ^ 2) + C 7 * (G * X ^ 1) - G by simp only [map_ofNat]; ring,
        show X * (8 * X - 3 : PowerSeries ℚ) = C 8 * X ^ 2 - C 3 * X ^ 1 by simp only [map_ofNat]; ring]
    ext n
    simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, cG]
    rcases n with _ | _ | _ | n
    · norm_num
    · norm_num
    · norm_num
    · simp (disch := omega) only [if_pos, if_neg, Nat.reduceSubDiff]
      simp [pow_succ]; ring
