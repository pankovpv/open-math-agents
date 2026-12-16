import OMAStatements.S_oeis_a246056

open OMA.S_oeis_a246056 Finset

private def sm (n j : ℕ) : ZMod 3 := (n.choose j : ZMod 3) ^ 2 * 2 ^ j
private def vv (n : ℕ) : ZMod 3 := ∑ j ∈ range (n + 1), sm n j
private def gd (n : ℕ) : Prop := Even n ∧ NoTwo (n / 2)

theorem OMA.solution : type_of% @OMA.S_oeis_a246056.main := by
  classical
  have sm_st (n j : ℕ) : sm n j = sm (n / 3) (j / 3) * sm (n % 3) (j % 3) := by
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hc := (ZMod.natCast_eq_natCast_iff _ _ 3).mpr (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3) (n := n) (k := j))
    push_cast at hc
    have hp : (2 : ZMod 3) ^ j = 2 ^ (j % 3) * 2 ^ (j / 3) := by
      conv_lhs => rw [show j = j % 3 + 3 * (j / 3) by omega]
      rw [pow_add, pow_mul, show (2 : ZMod 3) ^ 3 = 2 by decide]
    unfold sm; rw [hc, hp]; ring
  have val_st (n : ℕ) : vv n = vv (n / 3) * if n % 3 = 1 then 0 else 1 := by
    unfold vv
    have hs : ∑ j ∈ range (n + 1), sm n j = ∑ j ∈ range (3 * (n / 3 + 1)), sm n j :=
      sum_subset (range_mono (by omega)) fun j _ hj => by
        rw [mem_range] at hj; simp [sm, Nat.choose_eq_zero_of_lt (by omega : n < j)]
    have hr : ∑ j ∈ range 3, sm (n % 3) j = if n % 3 = 1 then 0 else 1 := by
      have : ∀ r : Fin 3, ∑ j ∈ range 3, sm r.val j = if r.val = 1 then 0 else 1 := by decide
      exact this ⟨n % 3, by omega⟩
    rw [hs]; simp only [sm_st n]
    rw [← hr, show 3 * (n / 3 + 1) = (n / 3 + 1) * 3 by omega, sum_mul_sum]
    simpa [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range, finProdFinEquiv] using
      (finProdFinEquiv (m := n / 3 + 1) (n := 3)).symm.sum_comp fun ij => sm (n / 3) ij.1.val * sm (n % 3) ij.2.val
  have nt_st (m t : ℕ) (ht : t < 3) : NoTwo (3 * m + t) ↔ t ≠ 2 ∧ NoTwo m := by
    by_cases hz : 3 * m + t = 0
    · obtain ⟨rfl, rfl⟩ : m = 0 ∧ t = 0 := by omega
      simp [NoTwo]
    · unfold NoTwo; rw [Nat.digits_def' (by decide) (by omega), show (3 * m + t) / 3 = m by omega, show (3 * m + t) % 3 = t by omega]; simp
  have gd_st (n : ℕ) : gd n ↔ n % 3 ≠ 1 ∧ gd (n / 3) := by
    unfold gd; simp only [Nat.even_iff]
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h
    · have he : n % 2 = 0 ↔ n / 3 % 2 = 0 := by omega
      refine ⟨fun ⟨hh, hn⟩ => ?_, fun ⟨_, hq, hn⟩ => ⟨he.mpr hq, ?_⟩⟩
      · have hq := he.mp hh; rw [show n / 2 = 3 * (n / 3 / 2) + 0 by omega, nt_st _ _ (by decide)] at hn; exact ⟨by omega, hq, hn.2⟩
      · rw [show n / 2 = 3 * (n / 3 / 2) + 0 by omega, nt_st _ _ (by decide)]; exact ⟨by decide, hn⟩
    · refine ⟨fun ⟨hh, hn⟩ => ?_, fun hn => (hn.1 h).elim⟩
      rw [show n / 2 = 3 * (n / 3 / 2) + 2 by omega, nt_st _ _ (by decide)] at hn; exact (hn.1 rfl).elim
    · have he : n % 2 = 0 ↔ n / 3 % 2 = 0 := by omega
      refine ⟨fun ⟨hh, hn⟩ => ?_, fun ⟨_, hq, hn⟩ => ⟨he.mpr hq, ?_⟩⟩
      · have hq := he.mp hh; rw [show n / 2 = 3 * (n / 3 / 2) + 1 by omega, nt_st _ _ (by decide)] at hn; exact ⟨by omega, hq, hn.2⟩
      · rw [show n / 2 = 3 * (n / 3 / 2) + 1 by omega, nt_st _ _ (by decide)]; exact ⟨by decide, hn⟩
  have vg (n : ℕ) : vv n = if gd n then 1 else 0 := by
    induction n using Nat.strong_induction_on with | h n ih =>
    by_cases hz : n = 0
    · subst n; rw [if_pos (by simp [gd, NoTwo])]; decide
    · rw [val_st, ih (n / 3) (by omega)]
      by_cases hm : n % 3 = 1
      · simp [hm, show ¬ gd n from fun h => (gd_st n).mp h |>.1 hm]
      · have hG : gd n ↔ gd (n / 3) := (gd_st n).trans (by simp [hm]); simp [hm, hG]
  intro n
  have he : (a n : ZMod 3) = if gd n then 1 else 0 := by
    rw [← vg]; unfold a vv; push_cast
    rw [sum_eq_single 0]
    · simp [sm]
    · intro k _ hk0; rw [show (3 : ZMod 3) = 0 by decide, zero_pow hk0, zero_mul]
    · simp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [if_pos (show gd n from h)] at he; simpa only [ZMod.val_natCast, ZMod.val_one] using congrArg ZMod.val he
  · rw [if_neg (show ¬ gd n from h)] at he; simpa only [ZMod.val_natCast, ZMod.val_zero] using congrArg ZMod.val he
