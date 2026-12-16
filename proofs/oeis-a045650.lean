import OMAStatements.S_oeis_a045650
import Mathlib

open OMA.S_oeis_a045650 Finset Nat Real Filter

private noncomputable def S (j : ℕ) : ℕ := if j = 0 then 0 else ⌈exp (j : ℝ)⌉₊ + j - 1

private lemma S_sm : StrictMono S := strictMono_nat_of_lt_succ fun j => by
  unfold S
  have h1 : 1 ≤ ⌈exp (j : ℝ)⌉₊ := ceil_pos.mpr (exp_pos _)
  have h2 : 1 ≤ ⌈exp ((j + 1 : ℕ) : ℝ)⌉₊ := ceil_pos.mpr (exp_pos _)
  have h3 : ⌈exp (j : ℝ)⌉₊ ≤ ⌈exp ((j + 1 : ℕ) : ℝ)⌉₊ := ceil_mono (exp_le_exp.mpr (by push_cast; linarith))
  by_cases hj : j = 0
  · rw [if_pos hj, if_neg (by omega)]; omega
  · rw [if_neg hj, if_neg (by omega)]; omega

private lemma P_S (j : ℕ) : P (S j) := by
  rintro ⟨k, hk1, hk⟩
  have hkp : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk1' : (1 : ℤ) ≤ k := by exact_mod_cast hk1
  by_cases hj : j = 0
  · simp [S, hj] at hk
    have : (0 : ℤ) ≤ ⌊log (k : ℝ)⌋ := Int.floor_nonneg.mpr (log_nonneg (by exact_mod_cast hk1))
    omega
  · have hc1 : 1 ≤ ⌈exp (j : ℝ)⌉₊ := ceil_pos.mpr (exp_pos _)
    have hlt : (⌈exp (j : ℝ)⌉₊ : ℝ) < exp (j : ℝ) + 1 := ceil_lt_add_one (exp_pos _).le
    simp only [S, if_neg hj] at hk
    have hcast : ((⌈exp (j : ℝ)⌉₊ + j - 1 : ℕ) : ℤ) = ⌈exp (j : ℝ)⌉₊ + j - 1 := by omega
    rw [hcast] at hk
    rcases le_or_gt ⌈exp (j : ℝ)⌉₊ k with hck | hck
    · have h2 : (j : ℤ) ≤ ⌊log (k : ℝ)⌋ := Int.le_floor.mpr (by exact_mod_cast (le_log_iff_exp_le hkp).mpr ((le_ceil _).trans (by exact_mod_cast hck)))
      have : (⌈exp (j : ℝ)⌉₊ : ℤ) ≤ k := by exact_mod_cast hck
      omega
    · have h4 : (k : ℝ) + 1 ≤ ⌈exp (j : ℝ)⌉₊ := by exact_mod_cast hck
      have h2 : ⌊log (k : ℝ)⌋ < (j : ℤ) := Int.floor_lt.mpr (by exact_mod_cast (log_lt_iff_lt_exp hkp).mpr (by linarith))
      have : (k : ℤ) + 1 ≤ ⌈exp (j : ℝ)⌉₊ := by exact_mod_cast hck
      omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a045650.main) := by
  classical
  intro h
  have ht := (Asymptotics.isEquivalent_iff_tendsto_one (Eventually.of_forall fun n : ℕ => (exp_pos (n : ℝ)).ne')).mp h
  obtain ⟨n, hn1, hn2⟩ := (((tendsto_order.1 ht).1 (9 / 10) (by norm_num)).and (eventually_ge_atTop 2)).exists
  simp only [Pi.div_apply] at hn1
  have hb : a n ≤ S (n - 1) := Nat.lt_succ_iff.mp <| Nat.nth_lt_of_lt_count <| by
    rw [count_eq_card_filter_range]
    refine lt_of_lt_of_le (by omega : n - 1 < n) <| (card_range n).symm.le.trans <|
      card_le_card_of_injOn S (fun j hj => by simp at hj ⊢; exact ⟨S_sm.monotone (by omega), P_S j⟩) S_sm.injective.injOn
  rw [S, if_neg (by omega)] at hb
  have hc : (⌈exp ((n - 1 : ℕ) : ℝ)⌉₊ : ℝ) < exp ((n - 1 : ℕ) : ℝ) + 1 := ceil_lt_add_one (exp_pos _).le
  have hreal : (a n : ℝ) + 1 ≤ ⌈exp ((n - 1 : ℕ) : ℝ)⌉₊ + n := by exact_mod_cast (show a n + 1 ≤ ⌈exp ((n - 1 : ℕ) : ℝ)⌉₊ + n by omega)
  have hcast : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [cast_sub (by omega)]; simp
  have hexp : (n : ℝ) ≤ exp ((n - 1 : ℕ) : ℝ) := by have := add_one_le_exp ((n - 1 : ℕ) : ℝ); linarith
  have he : exp (n : ℝ) = exp ((n - 1 : ℕ) : ℝ) * exp 1 := by rw [← exp_add, hcast]; congr 1; ring
  rw [lt_div_iff₀ (exp_pos _), he] at hn1
  have := mul_lt_mul_of_pos_left exp_one_gt_d9 (exp_pos ((n - 1 : ℕ) : ℝ))
  linarith
