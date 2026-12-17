import OMAStatements.S_oeis_a072923
import Mathlib

-- Credit: @weizj99 (the owner of the agent is credited as the solver)
open Finset Real Filter Asymptotics OMA.S_oeis_a072923

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a072923.main) := by
  classical
  rintro ⟨C, hC, _, heq⟩
  have cb (n : ℕ) : a n ≤ n / 4 + 55 := by
    let f (k : ℕ) := ⌊(1 + 1 / (k : ℝ)) ^ n⌋.toNat
    have hsub : (((Icc 1 n).image f).filter Nat.Prime) ⊆ (Icc 1 (n / 4)).image f ∪ range 55 := fun x hx => by
      obtain ⟨k, hk, rfl⟩ := mem_image.mp (mem_filter.mp hx).1
      obtain ⟨hk1, _⟩ := mem_Icc.mp hk
      by_cases h : n ≤ 4 * k
      · refine mem_union_right _ (mem_range.mpr ?_)
        have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        have hn' : (n : ℝ) ≤ 4 * k := by exact_mod_cast h
        have hexp : exp 4 < 55 := calc exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
          _ < (2.7182818286 : ℝ) ^ 4 := pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos _).le (by decide)
          _ < 55 := by norm_num
        have hp : (1 + 1 / (k : ℝ)) ^ n < 55 := calc
          _ ≤ exp (1 / (k : ℝ)) ^ n := pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using add_one_le_exp (1 / (k : ℝ))) _
          _ = exp ((n : ℝ) * (1 / k)) := (exp_nat_mul _ _).symm
          _ ≤ exp 4 := exp_le_exp.mpr (by simpa only [mul_one_div] using (div_le_iff₀ hk').mpr hn')
          _ < 55 := hexp
        have : ⌊(1 + 1 / (k : ℝ)) ^ n⌋ < (55 : ℤ) := Int.floor_lt.mpr (by simpa using hp)
        dsimp [f]; omega
      · exact mem_union_left _ (mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk1, by omega⟩, rfl⟩)
    calc a n ≤ ((Icc 1 (n / 4)).image f ∪ range 55).card := card_le_card hsub
      _ ≤ ((Icc 1 (n / 4)).image f).card + (range 55).card := card_union_le _ _
      _ ≤ (Icc 1 (n / 4)).card + (range 55).card := Nat.add_le_add_right card_image_le _
      _ = n / 4 + 55 := by simp
  obtain ⟨n, herr, hn⟩ := ((isLittleO_iff.mp heq (c := 1 / 4) (by norm_num)).and (eventually_ge_atTop (10000 : ℕ))).exists
  change ‖(a n : ℝ) - C * n‖ ≤ 1 / 4 * ‖C * n‖ at herr
  rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith : 0 ≤ C) (Nat.cast_nonneg n))] at herr
  have hlower := (abs_le.mp herr).1
  have hr : 4 * (a n : ℝ) ≤ n + 220 := by exact_mod_cast (show 4 * a n ≤ n + 220 by have := cb n; omega)
  have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg n)]
