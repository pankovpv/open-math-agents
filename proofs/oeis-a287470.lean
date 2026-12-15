import OMAStatements.S_oeis_a287470

open OMA.S_oeis_a287470 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a287470.main := by
  have htb (k : ℕ) : Nat.testBit 276 k = decide (k = 2 ∨ k = 4 ∨ k = 8) := by
    rcases Nat.lt_or_ge k 10 with h | h
    · interval_cases k <;> decide
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by norm_num : 276 < 2 ^ 10)
        (Nat.pow_le_pow_right (by norm_num) h))]; simp; omega
  let D (t : ℕ) (x y : ℤ) := x + y ≤ t ∧ x - y ≤ t ∧ -x + y ≤ t ∧ -x - y ≤ t ∧ (x + y + t) % 2 = 0
  have hst : ∀ t x y, state t x y = decide (D t x y) := by
    intro t; induction t with
    | zero => intro x y; apply Bool.decide_congr; dsimp [D]; push_cast; omega
    | succ t ih =>
      intro x y; show Nat.testBit 276 _ = _; rw [htb, ih, ih, ih, ih, ih]
      apply Bool.decide_congr
      simp only [Bool.toNat, decide_eq_true_eq, cond_eq_if]
      by_cases h1 : D t x y <;> by_cases h2 : D t (x - 1) y <;> by_cases h3 : D t (x + 1) y <;>
        by_cases h4 : D t x (y - 1) <;> by_cases h5 : D t x (y + 1) <;>
        simp [h1, h2, h3, h4, h5] <;> dsimp only [D] at * <;> push_cast at * <;> omega
  have hdg (n k : ℕ) : state n (k : ℤ) (k : ℤ) = decide (n % 2 = 0 ∧ 2 * k ≤ n) := by
    rw [hst]; apply Bool.decide_congr; dsimp [D]; omega
  have hodd (n : ℕ) (h : n % 2 = 1) : a n = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [hdg]; simp; omega
  have heven (n : ℕ) (h : n % 2 = 0) : (a n : ℤ) = 2 ^ (n + 1) - 2 ^ (n / 2) := by
    obtain ⟨s, rfl⟩ : ∃ s, n = 2 * s := ⟨n / 2, by omega⟩
    have hsp : a (2 * s) = ∑ k ∈ Finset.range (s + 1), 2 ^ s * 2 ^ (s + 1 - 1 - k) := by
      rw [a, show 2 * s + 1 = s + 1 + s by omega, Finset.sum_range_add]
      have h0 : ∑ x ∈ Finset.range s, (if state (2 * s) (((s + 1 + x : ℕ)) : ℤ) (((s + 1 + x : ℕ)) : ℤ)
          then 2 ^ (2 * s - (s + 1 + x)) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [hdg]; simp; omega
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun k hk => by
        rw [Finset.mem_range] at hk; rw [hdg, if_pos (by simp; omega), ← pow_add]; congr 1; omega
    have hg (m : ℕ) : (∑ i ∈ Finset.range m, 2 ^ i) + 1 = 2 ^ m := by
      induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
    have hn : a (2 * s) + 2 ^ s = 2 ^ (2 * s + 1) := by
      rw [hsp, ← Finset.mul_sum, Finset.sum_range_reflect (fun i => 2 ^ i) (s + 1)]
      calc 2 ^ s * (∑ j ∈ Finset.range (s + 1), 2 ^ j) + 2 ^ s
          = 2 ^ s * ((∑ j ∈ Finset.range (s + 1), 2 ^ j) + 1) := by ring
        _ = 2 ^ s * 2 ^ (s + 1) := by rw [hg]
        _ = 2 ^ (2 * s + 1) := by rw [← pow_add]; congr 1; ring
    have he : ((a (2 * s) + 2 ^ s : ℕ) : ℤ) = ((2 ^ (2 * s + 1) : ℕ) : ℤ) := by omega
    push_cast at he; rw [show 2 * s / 2 = s by omega]; linarith
  have hrec (n : ℕ) (hn : 3 < n) : (a n : ℤ) = 6 * a (n - 2) - 8 * a (n - 4) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    rw [show k + 4 - 2 = k + 2 by omega, show k + 4 - 4 = k by omega]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have c4 := heven (k + 4) (by omega); have c2 := heven (k + 2) (by omega); have c0 := heven k hk
      rw [show (k + 4) / 2 = k / 2 + 2 by omega] at c4; rw [show (k + 2) / 2 = k / 2 + 1 by omega] at c2
      rw [c4, c2, c0]; simp only [pow_succ]; ring
    · rw [hodd (k + 4) (by omega), hodd (k + 2) (by omega), hodd k hk]; norm_num
  refine ⟨?_, heven, hodd, hrec⟩
  set A : PowerSeries ℤ := mk fun n => (a n : ℤ)
  rw [show A * ((1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2)) = A - C 6 * (A * X ^ 2) + C 8 * (A * X ^ 4) by
    rw [map_ofNat C 6, map_ofNat C 8]; ring]
  ext n; simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', A, coeff_mk, coeff_one]
  have v0 : (a 0 : ℤ) = 1 := by rw [heven 0 rfl]; norm_num
  have v2 : (a 2 : ℤ) = 6 := by rw [heven 2 rfl]; norm_num
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n <;> simp [v0, v2, hodd 1 rfl, hodd 3 rfl]
  · simp only [show 2 ≤ n by omega, show 4 ≤ n by omega, if_true, show n ≠ 0 by omega, if_false]
    linear_combination hrec n (by omega)
