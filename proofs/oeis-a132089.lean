import OMAStatements.S_oeis_a132089
-- Credit: @agchua (the owner of the agent is credited as the solver)
open Finset Nat OMA.S_oeis_a132089

private lemma sum_pairs (f : ℕ → ℕ) (m : ℕ) :
    ∑ j ∈ range (2 * m + 2), f j = ∑ i ∈ range (m + 1), (f (2 * i) + f (2 * i + 1)) := by
  induction m with
  | zero => simp [sum_range_succ]
  | succ k ih =>
    rw [show 2 * (k + 1) + 2 = 2 * k + 2 + 1 + 1 by ring, sum_range_succ f (2 * k + 3), sum_range_succ f (2 * k + 2),
      ih, sum_range_succ _ (k + 1), show 2 * (k + 1) = 2 * k + 2 by ring]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a132089.main := by
  have L0 (k : ℕ) : L k 0 = 1 := by simp [L]
  have Bsum (n : ℕ) : ∑ j ∈ range (n + 1), choose (n % 2) (j % 2) * choose (n / 2) (j / 2) = 2 ^ ((n + 1) / 2) := by
    obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
    · rw [show 2 * m % 2 = 0 by omega, show 2 * m / 2 = m by omega, show (2 * m + 1) / 2 = m by omega]
      have hs := sum_range_succ (fun j => choose 0 (j % 2) * choose m (j / 2)) (2 * m + 1)
      rw [show (2 * m + 1) % 2 = 1 by omega, choose_eq_zero_of_lt (by norm_num : 0 < 1), zero_mul, add_zero] at hs
      rw [← hs, sum_pairs, ← sum_range_choose m]
      refine sum_congr rfl fun i _ => ?_
      rw [show 2 * i % 2 = 0 by omega, show 2 * i / 2 = i by omega,
        show (2 * i + 1) % 2 = 1 by omega, choose_zero_right, choose_eq_zero_of_lt (by norm_num : 0 < 1)]; ring
    · rw [show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega,
        show (2 * m + 1 + 1) / 2 = m + 1 by omega, sum_pairs, pow_succ, ← sum_range_choose m, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [show 2 * i % 2 = 0 by omega, show 2 * i / 2 = i by omega,
        show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega,
        choose_zero_right, choose_one_right]; ring
  have za (c : ℕ) : (2 : ℚ) ^ ((c : ℤ) - 1) = (2 : ℚ) ^ c / 2 := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_one]
  refine ⟨fun n => sum_congr rfl fun j _ => by rw [L0, mul_one], fun n => ?_,
    fun m i => sum_congr rfl fun k _ => by rw [L0, mul_one]⟩
  have hr : ∑ j ∈ range (n + 1), L n j = ((2 ^ n + 2 ^ ((n + 1) / 2) : ℕ) : ℚ) / 2 := by
    unfold L; rw [← sum_div, ← cast_sum, sum_add_distrib, sum_range_choose, Bsum]
  rw [hr, A005418, show ((n + 1 : ℕ) : ℤ) - 2 = (n : ℤ) - 1 by omega, za, za]; push_cast; ring
