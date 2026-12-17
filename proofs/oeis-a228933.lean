import OMAStatements.S_oeis_a228933

/- Giovanni Artico's A228933. Statement #19818, first Lean proof #25627.
The residual after the first digit is √5 − 2, of norm −1. Squaring sends
both possible norms to +1 and sends a trace q to q² − 2e. This single
transition gives the exceptional digit −18 as well as the infinite tail. -/
open OMA.S_oeis_a228933

private def F (x : ℝ) (q e : ℤ) : Prop :=
  0 < |x| ∧ |x| < 1 / 2 ∧ (q : ℝ) * |x| = 1 + (e : ℝ) * |x| ^ 2

private lemma rd {x q e} (s : e = 1 ∨ e = -1) (h : F x q e) : magnitude x = q := by
  obtain ⟨hp, hs, he⟩ := h
  rw [magnitude, round_eq_iff, Set.mem_Ico, (div_eq_iff hp.ne').2 (by nlinarith only [he] : 1 = ((q : ℝ) - e * |x|) * |x|)]
  rcases s with rfl | rfl <;> push_cast <;> constructor <;> linarith

private lemma adv {x q e} (s : e = 1 ∨ e = -1) (h : F x q e) :
    step x = (e : ℝ) * |x| ^ 2 ∧ F (step x) (q ^ 2 - 2 * e) 1 := by
  have st : step x = (e : ℝ) * |x| ^ 2 := by rw [step, rd s h]; linarith [h.2.2]
  refine ⟨st, ?_⟩
  obtain ⟨hp, hs, he⟩ := h
  have sq := congrArg (· ^ 2) he
  have bd := mul_self_lt_mul_self hp.le hs
  rcases s with rfl | rfl <;>
    simp only [F, st, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, abs_neg,
      abs_of_nonneg (sq_nonneg |x|)] <;>
    refine ⟨sq_pos_of_pos hp, by nlinarith, ?_⟩ <;> push_cast at * <;> nlinarith only [sq]

private def tr : ℕ → ℤ
  | 0 => 18
  | n + 1 => tr n ^ 2 - 2

theorem OMA.solution : type_of% @OMA.S_oeis_a228933.main := by
  let s := Real.sqrt 5
  have sq : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have lo : 2 < s := by nlinarith [Real.sqrt_nonneg 5]
  have hi : s < 5 / 2 := by nlinarith
  have x : residual 0 = (s - 1) / 2 := by
    change Real.goldenRatio - 1 = _; unfold Real.goldenRatio; dsimp [s]; ring
  have xp : 0 < residual 0 := by rw [x]; linarith
  have f1 : magnitude (residual 0) = 2 := by
    rw [magnitude, round_eq_iff, Set.mem_Ico, abs_of_pos xp, le_div_iff₀ xp, div_lt_iff₀ xp, x]
    constructor <;> norm_num <;> nlinarith
  have y : residual 1 = s - 2 := by
    change step (residual 0) = _; rw [step, f1, abs_of_pos xp, x]; push_cast; ring
  have yp : 0 < residual 1 := by rw [y]; linarith
  have init : F (residual 1) 4 (-1) := by
    unfold F; rw [abs_of_pos yp, y]; norm_num; exact ⟨by linarith, by linarith, by nlinarith⟩
  have st := adv (Or.inr rfl) init
  have neg : residual 2 < 0 := by
    change step (residual 1) < 0; rw [st.1]; push_cast; nlinarith [sq_pos_of_pos (abs_pos.mpr yp.ne')]
  have sts : ∀ k, F (residual (k + 2)) (tr k) 1 := fun k => by
    induction k with
    | zero => exact st.2
    | succ k ih => change F (step (residual (k + 2))) (tr k ^ 2 - 2) 1; simpa only [mul_one] using (adv (Or.inl rfl) ih).2
  have mg (k : ℕ) := rd (Or.inl rfl) (sts k)
  have pos (k : ℕ) : 0 < residual (k + 3) := by
    change 0 < step _; rw [(adv (Or.inl rfl) (sts k)).1]; simpa using sq_pos_of_pos (sts k).1
  have big : ∀ k, 2 ≤ tr k := fun k => by
    induction k with | zero => decide | succ k ih => change 2 ≤ tr k ^ 2 - 2; nlinarith
  refine ⟨by simpa [a, digit, xp.not_gt] using f1,
    by simpa [a, digit, yp.not_gt] using rd (Or.inr rfl) init,
    by simp [a, digit, neg, mg 0, tr], fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    change 0 < digit (residual (k + 3)); rw [digit, if_neg (pos k).not_gt, mg (k + 1)]; linarith [big (k + 1)]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    change digit (residual (k + 3)) = digit (residual (k + 2)) ^ 2 - 2
    rw [digit, if_neg (pos k).not_gt, mg (k + 1), digit, mg k]; split <;> simp [tr]
