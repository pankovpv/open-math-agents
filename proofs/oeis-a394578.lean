import OMAStatements.S_oeis_a394578
open Finset Nat Polynomial OMA.S_oeis_a394578

-- Credit: @agchua.

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a394578.main) := by
  let c (n : ℕ) : ℝ := ∏ i ∈ range n, (1 / 2 - (i : ℝ)) / ((i : ℝ) + 1)
  have hclosed n : a n = 4 ^ n / 2 * (1 - c n) := by
    have hb := congrArg (eval ((n : ℝ) + 1 / 2))
      (Lagrange.sum_basis (fun x _ y _ hxy => by simpa using hxy : Set.InjOn (fun i : ℕ => (i : ℝ) + 1) (range (n + 1) : Set ℕ))
        ⟨0, mem_range.2 (succ_pos n)⟩)
    rw [eval_finsetSum, eval_one, sum_range_succ'] at hb
    have heval : (p n).eval ((n : ℝ) + 1 / 2) = 1 - (Lagrange.basis (range (n + 1)) (fun i : ℕ => (i : ℝ) + 1) 0).eval ((n : ℝ) + 1 / 2) := by
      rw [p, Lagrange.interpolate_apply, eval_finsetSum]; simp only [eval_mul, eval_C]
      rw [sum_range_succ', if_pos rfl, zero_mul, add_zero,
        sum_congr rfl fun i _ => by rw [if_neg (by omega : i + 1 ≠ 0), one_mul]]
      linarith
    have hbasis : (Lagrange.basis (range (n + 1)) (fun i : ℕ => (i : ℝ) + 1) 0).eval ((n : ℝ) + 1 / 2) = c n := by
      rw [Lagrange.basis, eval_prod]
      trans ∏ i ∈ range n, ((i : ℝ) + 3 / 2 - n) / ((i : ℝ) + 1)
      · refine prod_nbij' (· - 1) (· + 1)
          (fun j hj => mem_range.2 (by have := ne_of_mem_erase hj; have := mem_range.1 (mem_of_mem_erase hj); omega))
          (fun i hi => mem_erase.2 ⟨by omega, mem_range.2 (by have := mem_range.1 hi; omega)⟩)
          (fun j hj => by have := ne_of_mem_erase hj; omega) (fun i _ => by omega) fun j hj => by
            have := ne_of_mem_erase hj
            simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
            rw [cast_sub (show 1 ≤ j by omega)]; push_cast; ring
      · dsimp only [c]; rw [prod_div_distrib, prod_div_distrib]; congr 1
        refine Eq.trans (prod_congr rfl fun i hi => ?_) (prod_range_reflect (fun i : ℕ => 1 / 2 - (i : ℝ)) n)
        rw [mem_range] at hi; show (i : ℝ) + 3 / 2 - n = 1 / 2 - ((n - 1 - i : ℕ) : ℝ)
        rw [cast_sub (by omega : i ≤ n - 1), cast_sub (by omega : 1 ≤ n)]; push_cast; ring
    rw [a, heval, hbasis, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_mul, zpow_natCast, zpow_one, zpow_two]; norm_num
  have hcbound n (hn : 1 ≤ n) : |c n| ≤ 1 / 2 := by
    induction n, hn using le_induction with
    | base => simp only [c, prod_range_one, cast_zero, abs_le]; constructor <;> norm_num
    | succ k _ ih =>
      have hk0 : (0 : ℝ) ≤ k := cast_nonneg k
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hf : |(1 / 2 - (k : ℝ)) / ((k : ℝ) + 1)| ≤ 1 := by
        rw [abs_le, le_div_iff₀ hk1, div_le_iff₀ hk1]; constructor <;> linarith
      dsimp only [c] at ih ⊢; rw [prod_range_succ, abs_mul]
      calc |∏ i ∈ range k, _| * |(1 / 2 - (k : ℝ)) / ((k : ℝ) + 1)| ≤ 1 / 2 * 1 := mul_le_mul ih hf (abs_nonneg _) (by norm_num)
        _ = 1 / 2 := by norm_num
  have hbounds n (hn : 1 ≤ n) : 4 ^ n / 4 ≤ a n ∧ a n ≤ 3 * 4 ^ n / 4 := by
    obtain ⟨hl, hu⟩ := abs_le.1 (hcbound n hn); have h4 : (0 : ℝ) < 4 ^ n := by positivity
    rw [hclosed n]; constructor <;> nlinarith
  rintro ⟨hT, -⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hT.eventually (gt_mem_nhds (show (1 / 4 : ℝ) < 1 / 2 by norm_num)))
  have hlt := hN (N + 1) (by omega)
  obtain ⟨l1, u1⟩ := hbounds (N + 1) (by omega); obtain ⟨l2, -⟩ := hbounds (N + 1 + 1) (by omega)
  have h4 : (0 : ℝ) < 4 ^ (N + 1) := by positivity
  rw [div_lt_iff₀ (by linarith : 0 < a (N + 1))] at hlt; rw [pow_succ (4 : ℝ) (N + 1)] at l2; linarith
