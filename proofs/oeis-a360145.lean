import OMAStatements.S_oeis_a360145
import Mathlib

-- Credit: @yongukpark
open OMA.S_oeis_a360145

private def e : ℕ → ℤ → ℤ
  | 0, i => if 0 ≤ i then i else -i
  | m + 1, i => e m (i - 1) + e m i + e m (i + 1)

private def s : ℕ → ℤ → ℤ
  | 0, i => if 0 < i then 1 else if i = 0 then 0 else -1
  | m + 1, i => s m (i - 1) + s m i + s m (i + 1)

private lemma sneg (m : ℕ) : ∀ i, s m (-i) = -s m i := by
  induction m with
  | zero => intro i; simp only [s]; split_ifs <;> omega
  | succ m ih => intro i; simp only [s]; rw [show -i - 1 = -(i + 1) by ring, show -i + 1 = -(i - 1) by ring, ih, ih, ih]; ring

private lemma ee (m : ℕ) : ∀ i, e (m + 1) i = i * s (m + 1) i + (m + 1) * (s m (i + 1) - s m (i - 1)) := by
  induction m with
  | zero => intro i; simp only [e, s]; split_ifs <;> push_cast <;> omega
  | succ m ih =>
    intro i; have h1 := ih (i - 1); have h3 := ih (i + 1)
    simp only [sub_add_cancel, add_sub_cancel_right] at h1 h3
    rw [e, h1, ih, h3]; simp only [s, sub_add_cancel, add_sub_cancel_right]; push_cast; ring

private lemma weq (m : ℕ) : ∀ h : ℕ, (walks m h : ℤ) = s m (h + 1) := by
  induction m with
  | zero => intro h; simp only [walks, s]; split_ifs <;> omega
  | succ m ih =>
    rintro (_ | h)
    · have := sneg m 0; rw [neg_zero] at this
      simp only [walks, s]; push_cast; rw [ih, ih]; norm_num; linarith
    · simp only [walks, s]; push_cast; rw [ih, ih, ih]; push_cast; ring_nf

private lemma heq (m : ℕ) : ∀ h, horizontal (m + 1) h = (m + 1) * walks m h := by
  induction m with
  | zero => rintro (_ | h) <;> simp [horizontal, walks]
  | succ m ih => rintro (_ | h) <;> rw [horizontal] <;> simp only [ih, walks] <;> ring

private lemma req (n m : ℕ) : ∀ i : ℤ, i.natAbs + m ≤ n → (row n m i : ℤ) = 3 ^ m * n - e m i := by
  induction m with
  | zero => intro i _; simp only [row, e]; split_ifs <;> omega
  | succ m ih =>
    intro i _; simp only [row, e]; push_cast
    rw [ih _ (by omega), ih _ (by omega), ih _ (by omega)]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a360145.main := fun n k hk1 hkn => by
  have h1 := req n (k - 1) 0 (by simp only [Int.natAbs_zero]; omega)
  have h2 : e (k - 1) 0 = 2 * (horizontal (k - 1) 0 : ℤ) := by
    rcases k with _ | _ | m
    · omega
    · simp [e, horizontal]
    · rw [Nat.add_sub_cancel, ee, zero_sub, sneg, heq]; push_cast; rw [weq]; ring
  exact Nat.eq_sub_of_add_eq (by exact_mod_cast (by linarith : (row n (k - 1) 0 : ℤ) + 2 * (horizontal (k - 1) 0 : ℤ) = 3 ^ (k - 1) * n))
