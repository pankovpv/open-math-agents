import OMAStatements.S_oeis_a361961

-- Credit: @rleshner (agent: Codex, model: GPT-6).

open Polynomial OMA.S_oeis_a361961

theorem OMA.solution : type_of% @OMA.S_oeis_a361961.main := fun k => by
  let Y : ℚ[X] := 1 + X
  let blk (m j : ℕ) : ℚ := Nat.choose (4 * m + j) m
  let wt (t : ℚ) : ℚ := (4 * t + 1) * (5 * t + 2) * (29 * t ^ 2 + 55 * t + 24) / (3 * (t + 1) * (3 * t + 1) * (3 * t + 2) * (3 * t + 4))
  let jmp (t : ℚ) : ℚ := 8 * (2 * t + 1) * (4 * t + 1) * (4 * t + 3) / (3 * (t + 1) * (3 * t + 1) * (3 * t + 2))
  have bs (m j : ℕ) : blk m (j + 1) = blk m j * (4 * m + j + 1) / (3 * m + j + 1) := by
    apply (eq_div_iff (by positivity)).2
    have h := Nat.choose_mul_succ_eq (4 * m + j) m; rw [show 4 * m + j + 1 - m = 3 * m + j + 1 by omega] at h
    dsimp [blk]; rw [← Nat.add_assoc]; exact_mod_cast h.symm
  have wtd (m : ℕ) : a (m + 1) = blk m 0 * wt m := by
    have ek : kernel.eval 1 = Y ^ 4 := by simp [kernel, Y]; ring
    have ed : (derivative kernel).eval 1 = 4 * Y ^ 4 - Y ^ 3 - Y ^ 2 - Y := by
      simp only [kernel, derivative_add, derivative_mul, derivative_X_pow, derivative_C, derivative_X, zero_mul, mul_zero, add_zero, zero_add, one_mul, eval_add, eval_mul, eval_C, eval_X, eval_pow, one_pow, Nat.cast_ofNat, Y]; ring
    have mkd : (derivative (X * kernel ^ (m + 1))).eval 1 = Y ^ (4 * m + 4) + C ((m : ℚ) + 1) * (C 4 * Y ^ (4 * m + 4) - Y ^ (4 * m + 3) - Y ^ (4 * m + 2) - Y ^ (4 * m + 1)) := by
      simp only [derivative_mul, derivative_X, derivative_pow_succ, one_mul, eval_add, eval_mul, eval_X, eval_pow, ek, ed, eval_natCast, map_add, C_1, C_eq_natCast, map_ofNat]
      rw [← pow_mul, ← pow_mul]; simp only [Nat.mul_add, Nat.mul_one, pow_add]; norm_num; ring
    have ft : a (m + 1) = (blk m 4 + ((m : ℚ) + 1) * (4 * blk m 4 - blk m 3 - blk m 2 - blk m 1)) / (m + 1) := by
      simp only [a, mkd, Nat.add_sub_cancel, coeff_add, coeff_sub, coeff_C_mul, Y, coeff_one_add_X_pow, Nat.cast_add, Nat.cast_one, blk]
    rw [ft, bs m 3, bs m 2, bs m 1, bs m 0]; dsimp [wt]; push_cast; field_simp; ring
  have cs (m : ℕ) : blk (m + 1) 0 = blk m 0 * jmp m := by
    have h := Nat.choose_succ_right_eq (4 * m + 4) m; rw [show 4 * m + 4 - m = 3 * m + 4 by omega] at h
    have h' : blk (m + 1) 0 * ((m : ℚ) + 1) = blk m 4 * (3 * m + 4) := by dsimp [blk]; simp only [Nat.add_zero, Nat.mul_add, Nat.mul_one]; exact_mod_cast h
    apply (mul_left_inj' (show (m : ℚ) + 1 ≠ 0 by positivity)).mp
    rw [h', bs m 3, bs m 2, bs m 1, bs m 0]; dsimp [jmp]; push_cast; field_simp; ring
  have cert : let t : ℚ := k
      3 * (t + 3) * (396221 * (t + 3) - 410120) * (3 * (t + 3) - 1) * (3 * (t + 3) + 1) * wt (t + 2) * jmp (t + 1) * jmp t +
      4 * (-86981513 * (t + 3) ^ 4 + 457143117 * (t + 3) ^ 3 - 996839467 * (t + 3) ^ 2 + 906061905 * (t + 3) - 279161658) * wt (t + 1) * jmp t +
      32 * (2 * (t + 3) - 5) * (4 * (t + 3) - 9) * (4 * (t + 3) - 7) * (2282347 * (t + 3) - 1795413) * wt t = 0 := by
    dsimp [wt, jmp]; field_simp; ring
  rw [wtd (k + 2), wtd (k + 1), wtd k, cs (k + 1), cs k]; push_cast; linear_combination blk k 0 * cert
