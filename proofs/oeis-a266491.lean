import OMAStatements.S_oeis_a266491

/-! Credit: @caa1982. -/
open OMA.S_oeis_a266491

private def s (n : ℕ) : ℤ := if n % 4 < 2 then 1 else 2

private def d : ℕ → ℕ → ℤ
  | 0, n => s n
  | i + 1, n => d i (n + 1) - d i n

private lemma da (i n : ℕ) : d (i + 1) (n + 2) = -d (i + 1) n := by
  induction i generalizing n with
  | zero =>
    have t (m : ℕ) : s (m + 2) + s m = 3 := by unfold s; split_ifs <;> omega
    simp only [d]; linarith only [t n, t (n + 1)]
  | succ i ih =>
    change d (i + 1) (n + 1 + 2) - d (i + 1) (n + 2) = -(d (i + 1) (n + 1) - d (i + 1) n)
    rw [ih, ih]; ring

private lemma P (b j n : ℕ) : d (2 * j + (b + 1)) n = (-2 : ℤ) ^ j * d (b + 1) (n + j) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    have u (i m : ℕ) : d (i + 3) m = -2 * d (i + 1) (m + 1) := by
      show d (i + 1) (m + 2) - d (i + 1) (m + 1) - (d (i + 1) (m + 1) - d (i + 1) m) = _; rw [da]; ring
    rw [show 2 * (j + 1) + (b + 1) = (2 * j + b) + 3 by ring, u,
      show 2 * j + b + 1 = 2 * j + (b + 1) by ring, ih, pow_succ, show n + 1 + j = n + (j + 1) by ring]
    ring

private lemma q (i n : ℕ) : row (i + 1) n = (n : ℤ) * d (i + 1) n + ((i : ℤ) + 1) * d i (n + 1) := by
  induction i generalizing n with
  | zero => change ((n : ℤ) + 1) * s (n + 1) - n * s n = n * (s (n + 1) - s n) + (0 + 1) * s (n + 1); ring
  | succ i ih => show row (i + 1) (n + 1) - row (i + 1) n = _; rw [ih, ih]; simp only [d]; push_cast; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a266491.main := by
  have g (i n : ℕ) : scale i ∣ row i n ∧ (row i 0 / scale i).natAbs = if i % 4 = 0 then 0 else i := by
    by_cases h : 2 ≤ i
    · obtain ⟨j, b, hb, rfl⟩ : ∃ j b, b < 2 ∧ i = 2 * j + b + 2 := ⟨i / 2 - 1, i % 2, by omega, by omega⟩
      have R (m : ℕ) : row (2 * j + b + 2) m = (-2 : ℤ) ^ j * ((m : ℤ) * d (b + 2) (m + j) +
          (↑(2 * j + b + 2) : ℤ) * d (b + 1) (m + 1 + j)) := by
        rw [show 2 * j + b + 2 = (2 * j + b + 1) + 1 by ring, q,
          show (2 * j + b + 1) + 1 = 2 * j + (b + 1 + 1) by ring, P (b + 1),
          show 2 * j + b + 1 = 2 * j + (b + 1) by ring, P b]; push_cast; ring
      have sp : (-2 : ℤ) ^ j = 2 ^ j * (-1) ^ j := by simp [← mul_pow]
      refine ⟨by rw [R, scale, show (2 * j + b + 2) / 2 - 1 = j by omega, sp, mul_assoc]; exact dvd_mul_right _ _, ?_⟩
      rw [R, scale, show (2 * j + b + 2) / 2 - 1 = j by omega, sp, mul_assoc,
        Int.mul_ediv_cancel_left _ (by positivity)]
      simp only [Nat.cast_zero, zero_mul, zero_add, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
      have ap : (d (b + 1) (0 + 1 + j)).natAbs = if b = 0 then (if (0 + 1 + j) % 2 = 0 then 0 else 1) else 1 := by
        interval_cases b <;> simp only [d, s] <;> split_ifs <;> norm_num <;> omega
      rw [ap]; split_ifs <;> omega
    · interval_cases i <;> norm_num [row, scale, base]
  exact ⟨fun i n => (g i n).1, fun i => (g i 0).2⟩
