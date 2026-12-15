import OMAStatements.S_oeis_a258170
open Finset Nat OMA.S_oeis_a258170

-- Credit: @agchua.

theorem OMA.solution : type_of% @OMA.S_oeis_a258170.main := by
  let F (m k : ℕ) : ℚ := ∑ i ∈ range (k + 1), (-1 : ℚ) ^ (k - i) * k.choose i * (i : ℚ) ^ m
  have hS m : ∀ k, F m k = (k.factorial : ℚ) * stirlingSecond m k := by
    induction m with
    | zero =>
      intro k; cases k with
      | zero => simp [F]
      | succ k =>
        have h := add_pow (1 : ℚ) (-1) (k + 1)
        rw [show (1 : ℚ) + -1 = 0 by norm_num, zero_pow (by omega : k + 1 ≠ 0)] at h
        rw [show stirlingSecond 0 (k + 1) = 0 from rfl, cast_zero, mul_zero, h]
        exact sum_congr rfl fun i _ => by ring
    | succ m ih =>
      intro k; cases k with
      | zero => simp [F, show stirlingSecond (m + 1) 0 = 0 from rfl]
      | succ k =>
        have hrec : F (m + 1) (k + 1) = ((k : ℚ) + 1) * (F m (k + 1) + F m k) := by
          have hsum : ∑ i ∈ range (k + 1), (-1 : ℚ) ^ (k + 1 - i) * (k + 1).choose i * (i : ℚ) ^ (m + 1) =
              ((k : ℚ) + 1) * (∑ i ∈ range (k + 1), (-1 : ℚ) ^ (k + 1 - i) * (k + 1).choose i * (i : ℚ) ^ m +
                ∑ i ∈ range (k + 1), (-1 : ℚ) ^ (k - i) * k.choose i * (i : ℚ) ^ m) := by
            rw [← sum_add_distrib, mul_sum]
            refine sum_congr rfl fun i hi => ?_
            have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
            have h := choose_mul_succ_eq k i
            have hc : (k.choose i : ℚ) * ((k : ℚ) + 1) = ((k + 1).choose i : ℚ) * ((k - i : ℕ) + 1) := by
              exact_mod_cast (by simpa [show k + 1 - i = k - i + 1 by omega] using h)
            rw [show k + 1 - i = k - i + 1 by omega]
            rw [cast_sub hik] at hc
            linear_combination (-(-1 : ℚ) ^ (k - i) * (i : ℚ) ^ m) * hc
          dsimp only [F]
          rw [sum_range_succ _ (k + 1), sum_range_succ _ (k + 1)]
          linear_combination hsum + (by push_cast; ring :
            (-1 : ℚ) ^ (k + 1 - (k + 1)) * (k + 1).choose (k + 1) * ((k + 1 : ℕ) : ℚ) ^ (m + 1) =
              ((k : ℚ) + 1) * ((-1 : ℚ) ^ (k + 1 - (k + 1)) * (k + 1).choose (k + 1) * ((k + 1 : ℕ) : ℚ) ^ m))
        rw [hrec, ih, ih, stirlingSecond_succ_succ, factorial_succ]; push_cast; ring
  have hgen n k (hn : n ≠ 0) (hd : ∀ d ∈ n.divisors, d ≠ 1 → n / d < k) : T n k = stirlingSecond n k := by
    have hswap : ∑ i ∈ range (k + 1), (-1 : ℚ) ^ (k - i) * k.choose i * A185651 n i =
        ∑ d ∈ n.divisors, (totient d : ℚ) * F (n / d) k := by
      simp only [A185651, cast_sum, cast_mul, cast_pow, mul_sum, F]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have hval : ∑ d ∈ n.divisors, (totient d : ℚ) * F (n / d) k = (k.factorial : ℚ) * stirlingSecond n k := by
      rw [sum_eq_single 1]
      · rw [Nat.totient_one, Nat.div_one, hS, cast_one, one_mul]
      · intro d hdm hd1; rw [hS, stirlingSecond_eq_zero_of_lt (hd d hdm hd1), cast_zero, mul_zero, mul_zero]
      · exact fun h1 => absurd (one_mem_divisors.mpr hn) h1
    rw [T, hswap, hval, ← mul_assoc, one_div_mul_cancel (cast_ne_zero.mpr (factorial_ne_zero k)), one_mul]
  refine ⟨fun n k hk hkn hn2 => hgen n k (by omega) fun d hd hd1 => ?_,
    fun n k hk _ hp => hgen n k hp.ne_zero fun d hd hd1 => ?_⟩
  · have hpos := pos_of_mem_divisors hd
    rw [div_lt_iff_lt_mul hpos]; have : k * 2 ≤ k * d := Nat.mul_le_mul_left k (by omega); omega
  · rcases hp.eq_one_or_self_of_dvd d (dvd_of_mem_divisors hd) with rfl | rfl
    · exact absurd rfl hd1
    · rw [Nat.div_self hp.pos]; omega
