import OMAStatements.S_oeis_a130095
import Mathlib.Tactic

open OMA.S_oeis_a130095 Filter Topology Finset
open scoped goldenRatio

theorem OMA.solution : type_of% @OMA.S_oeis_a130095.main := by
  let rest (n : ℕ) := ∑ d ∈ (n + 1).properDivisors, Nat.fib (2 * d - 1)
  let scaled (n : ℕ) : ℝ := (term (n + 1) : ℝ) / (φ ^ 2) ^ n
  have hsplit (n : ℕ) : term (n + 1) = Nat.fib (2 * n + 1) + rest n := by
    unfold term; dsimp only [rest]
    rw [← Nat.insert_self_properDivisors (Nat.succ_ne_zero n), sum_insert Nat.self_notMem_properDivisors, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
  have fibBound : ∀ n, Nat.fib n ≤ 2 ^ n ∧ Nat.fib (n + 1) ≤ 2 ^ n := fun n => by
    induction n with
    | zero => decide
    | succ n ih => change Nat.fib (n + 1) ≤ 2 ^ (n + 1) ∧ Nat.fib (n + 2) ≤ 2 ^ (n + 1); rw [Nat.fib_add_two, pow_succ]; omega
  have restBound (n : ℕ) : rest n ≤ (n + 1) * 2 ^ n := by
    have count : (n + 1).properDivisors.card ≤ n + 1 := by
      simpa using card_le_card (fun d hd => mem_range.mpr (Nat.mem_properDivisors.mp hd).2 : (n + 1).properDivisors ⊆ range (n + 1))
    calc rest n ≤ ∑ _d ∈ (n + 1).properDivisors, 2 ^ n := sum_le_sum fun d hd => by
          obtain ⟨⟨c, hc⟩, lt⟩ := Nat.mem_properDivisors.mp hd
          have : 2 ≤ c := by by_contra! bad; interval_cases c <;> simp_all
          have := Nat.mul_le_mul_left d this
          exact (Nat.fib_mono (show 2 * d - 1 ≤ n by omega)).trans (fibBound n).1
      _ = (n + 1).properDivisors.card * 2 ^ n := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ count
  have baseGt : 2 < φ ^ 2 := by linarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  have pos : 0 < φ ^ 2 := by linarith
  have small : 2 / φ ^ 2 < 1 := (div_lt_one pos).mpr baseGt
  have nonneg : 0 ≤ 2 / φ ^ 2 := by positivity
  have geoConj := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ ψ ^ 2 / φ ^ 2 by positivity)
    ((div_lt_one pos).mpr (by linarith [Real.goldenConj_sq, Real.goldenConj_neg, baseGt]))
  have bound : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (2 / φ ^ 2) ^ n) atTop (𝓝 0) := by
    simpa only [zero_add, add_mul, one_mul] using (tendsto_self_mul_const_pow_of_lt_one nonneg small).add (tendsto_pow_atTop_nhds_zero_of_lt_one nonneg small)
  have neg : Tendsto (fun n : ℕ => (rest n : ℝ) / (φ ^ 2) ^ n) atTop (𝓝 0) :=
    squeeze_zero (fun _ => by positivity) (fun n => by
      rw [div_pow (2 : ℝ) (φ ^ 2) n, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by exact_mod_cast restBound n) (by positivity)) bound
  have large : Tendsto (fun n : ℕ => (Nat.fib (2 * n + 1) : ℝ) / (φ ^ 2) ^ n) atTop (𝓝 (φ / Real.sqrt 5)) := by
    have lead (n : ℕ) : (Nat.fib (2 * n + 1) : ℝ) / (φ ^ 2) ^ n = (φ - ψ * (ψ ^ 2 / φ ^ 2) ^ n) / Real.sqrt 5 := by
      rw [Real.coe_fib_eq, pow_succ φ (2 * n), pow_succ ψ (2 * n), pow_mul φ 2 n, pow_mul ψ 2 n, div_pow (ψ ^ 2) (φ ^ 2) n]
      field_simp [Real.goldenRatio_pos.ne', Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 5)]
    simpa only [lead, mul_zero, sub_zero] using ((tendsto_const_nhds (x := φ)).sub (geoConj.const_mul ψ)).div_const (Real.sqrt 5)
  have norm : Tendsto scaled atTop (𝓝 (φ / Real.sqrt 5)) := by
    have h : Tendsto (fun n : ℕ => (Nat.fib (2 * n + 1) : ℝ) / (φ ^ 2) ^ n + (rest n : ℝ) / (φ ^ 2) ^ n) atTop (𝓝 (φ / Real.sqrt 5)) := by
      simpa only [add_zero] using large.add neg
    exact h.congr fun n => by simp only [scaled, hsplit, Nat.cast_add, add_div]
  apply (tendsto_add_atTop_iff_nat 2).mp
  have coef : φ / Real.sqrt 5 ≠ 0 := by positivity
  have hrat : Tendsto (fun n => φ ^ 2 * (scaled (n + 1) / scaled n)) atTop (𝓝 (φ ^ 2)) := by
    simpa only [div_self coef, mul_one, Pi.div_apply, Function.comp_apply] using ((norm.comp (tendsto_add_atTop_nat 1)).div norm coef).const_mul (φ ^ 2)
  refine hrat.congr fun n => ?_
  have nz : (term (n + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (show 0 < term (n + 1) by rw [hsplit]; have := Nat.fib_pos.mpr (show 0 < 2 * n + 1 by omega); omega).ne'
  change φ ^ 2 * (scaled (n + 1) / scaled n) = (term (n + 2) : ℝ) / (term (n + 1) : ℝ)
  simp only [scaled, pow_succ]; field_simp [nz, Real.goldenRatio_pos.ne']
