import OMAStatements.S_oeis_a239907
-- Credit: @bnb9001

open Finset OMA.S_oeis_a239907

private theorem low_ones (m k : ℕ) : (∀ j < k, m / 2 ^ j % 2 = 1) ↔ m % 2 ^ k = 2 ^ k - 1 := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Nat.mod_pow_succ, pow_succ]
    have hP : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hr := Nat.mod_lt m (by positivity : 0 < 2 ^ k)
    have hc := Nat.mod_lt (m / 2 ^ k) (by norm_num : 0 < 2)
    refine ⟨fun h => by rw [ih.mp fun j hj => h j (by omega), h k (by omega)]; omega, fun h j hj => ?_⟩
    have hb : m % 2 ^ k = 2 ^ k - 1 ∧ m / 2 ^ k % 2 = 1 := by
      rcases (show m / 2 ^ k % 2 = 0 ∨ m / 2 ^ k % 2 = 1 by omega) with c | c
      · rw [c, mul_zero, add_zero] at h; omega
      · rw [c, mul_one] at h; exact ⟨by omega, c⟩
    rcases Nat.lt_or_ge j k with hjk | hjk
    · exact ih.mpr hb.1 j hjk
    · exact show j = k by omega ▸ hb.2

private theorem alt_sum (t : ℕ) : ∑ k ∈ Icc 1 t, (-1 : ℤ) ^ (k + 1) = (t % 2 : ℕ) := by
  induction t with
  | zero => simp [Nat.mod_one]
  | succ t ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rw [show s + s + 1 + 1 = 2 * (s + 1) by ring, pow_mul]; norm_num; omega
    · rw [show 2 * s + 1 + 1 + 1 = 2 * (s + 1) + 1 by ring, pow_succ, pow_mul]; norm_num; push_cast; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a239907.main := by
  have ones_iff (m k : ℕ) : (∀ j < k, m / 2 ^ j % 2 = 1) ↔ k ≤ padicValNat 2 (m + 1) := by
    rw [low_ones, ← padicValNat_dvd_iff_le (by omega), Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
    have hP : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hr := Nat.mod_lt m (by positivity : 0 < 2 ^ k)
    rcases Nat.eq_or_lt_of_le hP with hP1 | hP1
    · rw [← hP1]; simp
    · rw [Nat.mod_eq_of_lt hP1]
      rcases Nat.lt_or_ge (m % 2 ^ k + 1) (2 ^ k) with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have heq : m % 2 ^ k = 2 ^ k - 1 := by omega
        rw [heq, Nat.sub_add_cancel hP, Nat.mod_self]; omega
  intro n
  unfold a cn A329320 A035263
  simp only [card_filter, Nat.cast_sum, mul_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm]
  have hF : ∑ x ∈ range n, ∑ k ∈ Icc 1 n, (-1 : ℤ) ^ (k + 1) * (if ∀ j < k, n.testBit (x + j) then 1 else 0) =
      ∑ i ∈ range n, ((padicValNat 2 (n / 2 ^ i + 1) % 2 : ℕ) : ℤ) := by
    refine sum_congr rfl fun i _ => ?_
    have hv : padicValNat 2 (n / 2 ^ i + 1) ≤ n := by
      have := Nat.le_of_dvd (Nat.succ_pos _) (pow_padicValNat_dvd (p := 2) (n := n / 2 ^ i + 1))
      have := Nat.lt_two_pow_self (n := padicValNat 2 (n / 2 ^ i + 1))
      have := Nat.div_le_self n (2 ^ i); omega
    have htr : ∑ k ∈ Icc 1 n, (-1 : ℤ) ^ (k + 1) * (if k ≤ padicValNat 2 (n / 2 ^ i + 1) then 1 else 0) =
        (padicValNat 2 (n / 2 ^ i + 1) % 2 : ℕ) := by
      rw [← alt_sum]; simp only [mul_ite, mul_one, mul_zero]; rw [← sum_filter]
      congr 1; ext k; simp only [mem_filter, mem_Icc]; omega
    rw [← htr]; refine sum_congr rfl fun k _ => ?_; congr 1
    have key : (∀ j < k, n.testBit (i + j)) ↔ k ≤ padicValNat 2 (n / 2 ^ i + 1) := by
      rw [← ones_iff]; refine forall_congr' fun j => imp_congr_right fun _ => ?_
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff, pow_add, Nat.div_div_eq_div_mul]
    simp [key]
  rw [hF]; congr 1
  have hG : ∑ k ∈ range (Nat.log 2 n + 1), ((1 - (padicValNat 2 (1 + n / 2 ^ k) + 1) % 2 : ℕ) : ℤ) =
      ∑ k ∈ range (Nat.log 2 n + 1), ((padicValNat 2 (n / 2 ^ k + 1) % 2 : ℕ) : ℤ) :=
    sum_congr rfl fun k _ => by congr 1; rw [add_comm 1]; omega
  rw [hG]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · symm; refine sum_subset (fun k hk => ?_) (fun k hk hk' => ?_)
    · simp only [mem_range] at hk ⊢; have := Nat.log_lt_self 2 hn.ne'; omega
    · simp only [mem_range, not_lt] at hk hk'
      rw [Nat.div_eq_of_lt (Nat.lt_pow_of_log_lt (by norm_num) (by omega))]; simp
