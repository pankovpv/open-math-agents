import OMAStatements.S_oeis_a228931

-- Giovanni Artico's A228931, statement #19737 and first Lean proof #25587.
open OMA.S_oeis_a228931

private lemma rm {x : ℝ} {q : ℤ} (hx : 0 < |x|) (lo : ((q : ℝ) - 1 / 2) * |x| ≤ 1)
    (hi : 1 < ((q : ℝ) + 1 / 2) * |x|) : magnitude x = q := by
  rw [magnitude, round_eq_iff, Set.mem_Ico, le_div_iff₀ hx, div_lt_iff₀ hx]; exact ⟨lo, hi⟩

private def ok (z : ℝ) := |z| < 1 / 2 ∧ (magnitude z : ℝ) * |z| = 1 + z ^ 2

private lemma adv {z : ℝ} (h : ok z) : ok (step z) ∧ 0 < digit (step z) ∧ digit (step z) = digit z ^ 2 - 2 := by
  obtain ⟨sm, eq⟩ := h
  have pos : 0 < z ^ 2 := sq_pos_of_ne_zero fun hz => by subst hz; norm_num at eq
  have bd : z ^ 2 < 1 / 2 := by nlinarith [sq_abs z, abs_nonneg z, mul_self_lt_mul_self (abs_nonneg z) sm]
  have ssq : step z = z ^ 2 := by unfold step; linarith
  let q := magnitude z ^ 2 - 2
  have tr : (q : ℝ) * z ^ 2 = 1 + (z ^ 2) ^ 2 := by
    dsimp [q]; push_cast
    linear_combination congrArg (fun t : ℝ => t ^ 2) eq + (magnitude z : ℝ) ^ 2 * (sq_abs z).symm
  have nxt : magnitude (z ^ 2) = q := by
    apply rm <;> rw [abs_of_pos pos]
    · exact pos
    · nlinarith [mul_pos pos (sub_pos.mpr bd)]
    · nlinarith [sq_nonneg (z ^ 2)]
  rw [ssq]
  have qpos : 0 < (q : ℝ) := pos_of_mul_pos_left (tr.symm ▸ by positivity) pos.le
  have dn : digit (z ^ 2) = q := by simp [digit, pos.not_gt, nxt]
  refine ⟨⟨by simpa [abs_of_pos pos] using bd, by simpa [abs_of_pos pos, nxt] using tr⟩,
    dn ▸ (by exact_mod_cast qpos), ?_⟩
  rw [dn]; unfold q digit; split <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a228931.main := by
  let s := Real.sqrt 2
  have hsq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have lo : 141 / 100 < s := by nlinarith [Real.sqrt_nonneg 2]
  have hi : s < 142 / 100 := by nlinarith
  have x : residual 0 = s - 1 := rfl
  have xp : 0 < residual 0 := by rw [x]; linarith
  have f1 : magnitude (residual 0) = 2 := by apply rm <;> rw [abs_of_pos xp, x] <;> norm_num <;> linarith
  have y : residual 1 = 2 * s - 3 := by change step (residual 0) = _; rw [step, f1, abs_of_pos xp, x]; push_cast; ring
  have yn : residual 1 < 0 := by rw [y]; linarith
  have f2 : magnitude (residual 1) = 6 := by apply rm <;> rw [abs_of_neg yn, y] <;> norm_num <;> linarith
  have inv (k : ℕ) : ok (residual (k + 1)) := by
    induction k with
    | zero => unfold ok; rw [Nat.zero_add, f2, abs_of_neg yn, y]; norm_num; exact ⟨by linarith, by nlinarith⟩
    | succ k ih => exact (adv ih).1
  refine ⟨by simpa [a, digit, xp.not_gt] using f1, by simp [a, digit, yn, f2],
    fun n hn => let ⟨k, h⟩ := Nat.exists_eq_add_of_le' hn; h ▸ (adv (inv k)).2.1,
    fun n hn => let ⟨k, h⟩ := Nat.exists_eq_add_of_le' hn; h ▸ (adv (inv k)).2.2⟩
