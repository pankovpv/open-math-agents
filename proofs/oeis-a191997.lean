import OMAStatements.S_oeis_a191997
import Mathlib

open OMA.S_oeis_a191997 Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a191997.main) := by
  intro hlim
  set g : Nat.Primes → ℝ := fun p => if (p : ℕ) = 2 then 1 else 1 - (1 / (((p : ℕ) : ℝ) - 1)) ^ 2 with hg
  have gpos (p : Nat.Primes) : 0 < g p := by
    simp only [hg]; split_ifs with h
    · norm_num
    · have h3 : (3 : ℝ) ≤ (p : ℕ) := by exact_mod_cast (show 3 ≤ (p : ℕ) by have := p.2.two_le; omega)
      have : (1 / (((p : ℕ) : ℝ) - 1)) ^ 2 ≤ 1 / 4 := by rw [div_pow, one_pow, div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
      linarith
  have gle (p : Nat.Primes) : g p ≤ 1 := by
    simp only [hg]; split_ifs
    · exact le_rfl
    · linarith [sq_nonneg (1 / (((p : ℕ) : ℝ) - 1))]
  have hsum0 : Summable fun n : ℕ => (1 / ((n : ℝ) - 1)) ^ 2 := by
    rw [← summable_nat_add_iff 2]
    refine ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).congr fun n => ?_
    push_cast; rw [show (n : ℝ) + 2 - 1 = n + 1 by ring, div_pow, one_pow]
  have hs2 : Summable fun p : Nat.Primes => if (p : ℕ) = 2 then (0 : ℝ) else (1 / (((p : ℕ) : ℝ) - 1)) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => by split_ifs; exact le_rfl; exact sq_nonneg _)
      (fun _ => by split_ifs; exact sq_nonneg _; exact le_rfl) (hsum0.comp_injective Subtype.val_injective)
  have hlog : Summable fun p => Real.log (g p) :=
    (Real.summable_log_one_add_of_summable hs2.neg).congr fun p => by simp only [hg]; split_ifs; norm_num; congr 1
  have hmult : Multipliable g := Real.multipliable_of_summable_log gpos hlog
  have Tpos : 0 < ∏' p, g p := by rw [← Real.rexp_tsum_eq_tprod gpos hlog]; exact Real.exp_pos _
  have Tle (s : Finset Nat.Primes) : ∏' p, g p ≤ ∏ p ∈ s, g p := by
    refine le_of_tendsto hmult.hasProd ?_
    filter_upwards [eventually_ge_atTop s] with t hst
    rw [← Finset.prod_sdiff hst]
    have h1 : ∏ p ∈ t \ s, g p ≤ 1 := Finset.prod_le_one (fun p _ => (gpos p).le) (fun p _ => gle p)
    have h2 : 0 ≤ ∏ p ∈ s, g p := Finset.prod_nonneg fun p _ => (gpos p).le
    nlinarith
  let P : ℕ → Nat.Primes := fun j => ⟨prime j, Nat.prime_nth_prime _⟩
  have hbound (n : ℕ) : 2 * ∏' p, g p ≤ partialProduct n := by
    have hPP : partialProduct n = 2 * ∏ p ∈ (Finset.Icc 2 n).image P, g p := by
      unfold partialProduct; rw [Finset.prod_image]
      · congr 1; refine Finset.prod_congr rfl fun j hj => ?_
        have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
        have hne : prime j ≠ 2 := fun h => by
          unfold prime at h; rw [← Nat.nth_prime_zero_eq_two] at h
          have := Nat.nth_injective Nat.infinite_setOfPred_prime h; omega
        simp [hg, P, hne]
      · intro x hx y hy hxy
        have hx2 := (Finset.mem_Icc.mp hx).1; have hy2 := (Finset.mem_Icc.mp hy).1
        have := Nat.nth_injective Nat.infinite_setOfPred_prime (congrArg Subtype.val hxy); omega
    rw [hPP]; linarith [Tle ((Finset.Icc 2 n).image P)]
  have hlim' : Tendsto partialProduct atTop (𝓝 (∏' p, g p)) := hlim
  have := ge_of_tendsto' hlim' hbound
  linarith
