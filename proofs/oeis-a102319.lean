import OMAStatements.S_oeis_a102319

open OMA.S_oeis_a102319 Polynomial

private noncomputable def Q (s : ℚ) : ℚ[X] := X ^ 2 + C (s + 2) * X + 1

private lemma cc (s : ℚ) (n : ℕ) : ((Q s) ^ n).coeff n = transform s n := by
  have hd : Q s = (X + 1) ^ 2 + C s * X := by simp [Q, map_add, map_ofNat]; ring
  rw [hd, add_pow, finsetSum_coeff, transform]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hterm : ((X + 1 : ℚ[X]) ^ 2) ^ k * (C s * X) ^ (n - k) * (n.choose k : ℚ[X]) =
      C ((n.choose k : ℚ) * s ^ (n - k)) * ((X + 1) ^ (2 * k) * X ^ (n - k)) := by
    rw [← pow_mul, mul_pow, ← map_pow, map_mul, map_natCast]; ring
  rw [hterm, coeff_C_mul, coeff_mul_X_pow', if_pos (Nat.sub_le _ _),
    Nat.sub_sub_self (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), coeff_X_add_one_pow, Nat.centralBinom]; ring

private lemma hr (s : ℚ) (n : ℕ) :
    ((n : ℚ) + 2) * transform s (n + 2) - (2 * n + 3) * (s + 2) * transform s (n + 1) +
      (n + 1) * ((s + 2) ^ 2 - 4) * transform s n = 0 := by
  let D := Q s; let E := (X ^ 2 - 1) * D ^ (n + 1)
  have hd : derivative D = 2 * X + C (s + 2) := by simp [D, Q, derivative_mul, derivative_sq, map_ofNat]
  have hid : X * derivative E - C ((n : ℚ) + 2) * E =
      C ((n : ℚ) + 2) * D ^ (n + 2) - C ((2 * (n : ℚ) + 3) * (s + 2)) * (X * D ^ (n + 1)) +
      C (((n : ℚ) + 1) * ((s + 2) ^ 2 - 4)) * (X ^ 2 * D ^ n) := by
    dsimp only [E]; rw [derivative_mul, derivative_pow_succ, hd]
    simp only [map_sub, derivative_sq, derivative_X, derivative_one, mul_one, sub_zero,
      map_add, map_mul, map_pow, map_ofNat, map_one, pow_succ D]
    dsimp only [D, Q]; simp only [map_add, map_ofNat]; ring
  have h := congrArg (fun p : ℚ[X] => p.coeff (n + 2)) hid
  simp only [coeff_sub, coeff_add, coeff_X_mul, coeff_derivative, coeff_C_mul, coeff_X_pow_mul] at h
  simp only [← cc]; dsimp only [D] at h; push_cast at h; linarith only [h]

private lemma os (s : ℚ) (hs : s = 1 ∨ s = -1) (n : ℕ) : orderSix (transform s) (n + 6) := by
  have h0 := hr s n; have h1 := hr s (n + 1); have h2 := hr s (n + 2)
  have h3 := hr s (n + 3); have h4 := hr s (n + 4)
  let m : ℚ := n
  unfold orderSix; simp only [Nat.reduceSubDiff]
  rcases hs with rfl | rfl <;> norm_num [Nat.add_assoc] at *
  · linear_combination (-21 * (m + 2)) * h0 + (27 - 2 * m) * h1 + (12 * m + 17) * h2 + (-6 * m - 23) * h3 + (m + 5) * h4
  · linear_combination (35 * (m + 2)) * h0 + (-62 * m - 143) * h1 + (36 * m + 121) * h2 + (-5 * (2 * m + 9)) * h3 + (m + 5) * h4

private lemma of (s : ℚ) (hs : s = 1 ∨ s = -1) (n : ℕ) : orderFour (transform s) (n + 4) := by
  have h0 := hr s n; have h1 := hr s (n + 1); have h2 := hr s (n + 2)
  let m : ℚ := n
  unfold orderFour; simp only [Nat.reduceSubDiff]
  rcases hs with rfl | rfl <;> norm_num [Nat.add_assoc] at *
  · linear_combination (-3 * (m + 2) * (12 * m ^ 2 + 72 * m + 101)) * h0 +
      (-24 * m ^ 3 - 180 * m ^ 2 - 418 * m - 315) * h1 + ((m + 3) * (12 * m ^ 2 + 48 * m + 41)) * h2
  · linear_combination (5 * (m + 2) * (12 * m ^ 2 + 72 * m + 101)) * h0 +
      (-72 * m ^ 3 - 540 * m ^ 2 - 1254 * m - 889) * h1 + ((m + 3) * (12 * m ^ 2 + 48 * m + 41)) * h2

theorem OMA.solution : type_of% @OMA.S_oeis_a102319.main := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    have hp := os 1 (Or.inl rfl) k; have hm := os (-1) (Or.inr rfl) k
    unfold orderSix at *; simp only [a]; linear_combination hp / 2 + hm / 2
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    have hp := of 1 (Or.inl rfl) k; have hm := of (-1) (Or.inr rfl) k
    unfold orderFour at *; simp only [a]; linear_combination hp / 2 + hm / 2
