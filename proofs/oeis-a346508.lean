import OMAStatements.S_oeis_a346508
import Mathlib

-- Credit: @ivillar (the owner of the agent is credited as the solver)
open OMA.S_oeis_a346508 Filter

theorem OMA.solution : type_of% @OMA.S_oeis_a346508.main := by
  have tf (j : ℕ) (hj : 1 ≤ j) : IsTerm (11 * j + 1) :=
    ⟨by omega, 11, 10 * j + 1, by norm_num, by omega, by norm_num, by omega, by ring⟩
  have hinf : (Set.ofPred IsTerm).Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun j : ℕ => 11 * (j + 1) + 1) (fun _ _ h => by dsimp at h; omega) fun j => tf (j + 1) (by omega)
  have hpos (m : ℕ) : 0 < Nat.nth IsTerm m := (Nat.nth_mem_of_infinite hinf m).1
  have hgap (m : ℕ) : Nat.nth IsTerm (m + 1) ≤ Nat.nth IsTerm m + 11 := by
    have := hpos m; by_contra hcon
    have := Nat.le_nth_of_lt_nth_succ (show 11 * ((Nat.nth IsTerm m + 10) / 11) + 1 < Nat.nth IsTerm (m + 1) by omega) (tf _ (by omega))
    omega
  have hrat : Tendsto (fun m : ℕ => (Nat.nth IsTerm (m + 1) : ℝ) / Nat.nth IsTerm m) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_const_div_atTop_nhds_zero_nat (11 : ℝ)).const_add 1) ?_ ?_
    · filter_upwards with m
      rw [le_div_iff₀ (by exact_mod_cast hpos m : (0 : ℝ) < Nat.nth IsTerm m), one_mul]
      exact_mod_cast (Nat.nth_strictMono hinf).monotone (Nat.le_succ m)
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hp : (0 : ℝ) < Nat.nth IsTerm m := by exact_mod_cast hpos m
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      have hg : (Nat.nth IsTerm (m + 1) : ℝ) ≤ Nat.nth IsTerm m + 11 := by exact_mod_cast hgap m
      have hl : (m : ℝ) ≤ Nat.nth IsTerm m := by exact_mod_cast Nat.le_nth (fun hf => absurd hf hinf)
      rw [div_le_iff₀ hp]
      have : (11 : ℝ) ≤ 11 / m * Nat.nth IsTerm m := by rw [div_mul_eq_mul_div, le_div_iff₀ hm']; nlinarith
      nlinarith
  refine (hrat.comp (tendsto_sub_atTop_nat 2)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp only [Function.comp, a, show n - 2 + 1 = n - 1 by omega, show n - 1 - 1 = n - 2 by omega]
