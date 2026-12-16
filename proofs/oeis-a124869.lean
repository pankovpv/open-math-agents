import OMAStatements.S_oeis_a124869
import Mathlib

open PowerSeries OMA.S_oeis_a124869

private def P : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (-(P n).1 + 3 * (P n).2, -3 * (P n).1 - (P n).2)

private def u : ℕ → ℤ
  | 0 => 1 | 1 => -1 | 2 => -1 | 3 => 13 | 4 => 7 | 5 => -79 | 6 => 11 | 7 => 307
  | n + 8 => 14 * u (n + 4) - 625 * u n

private def e (n : ℕ) : ℕ := 2 * (n / 4) + (if n % 4 = 2 then 3 else if n % 4 = 3 then 1 else 0)

private lemma bp (n : ℕ) : base ^ n = ⟨((P n).1 : ℚ) / 10 ^ n, ((P n).2 : ℚ) / 10 ^ n⟩ := by
  induction n with
  | zero => rw [pow_zero]; ext <;> simp [P] <;> rfl
  | succ n ih =>
    rw [pow_succ, ih]; ext
    · simp only [QuadraticAlgebra.re_mul, base, P]; push_cast; field_simp; ring
    · simp only [QuadraticAlgebra.im_mul, base, P]; push_cast; field_simp; ring

private lemma closed (n : ℕ) : (P n).1 = 2 ^ e n * u n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
    | m + 8 =>
      have hpr : (P (m + 8)).1 = 56 * (P (m + 4)).1 - 10000 * (P m).1 := by simp only [P]; ring
      have he : e (m + 8) = e m + 4 ∧ e (m + 4) = e m + 2 := by
        unfold e
        rw [show (m + 8) / 4 = m / 4 + 2 by omega, show (m + 4) / 4 = m / 4 + 1 by omega,
          show (m + 8) % 4 = m % 4 by omega, show (m + 4) % 4 = m % 4 by omega]
        constructor <;> split_ifs <;> omega
      rw [hpr, ih (m + 4) (by omega), ih m (by omega), he.1, he.2]
      simp only [u, pow_add]; ring

private lemma umod (n : ℕ) : u n % 10 = 1 ∨ u n % 10 = 3 ∨ u n % 10 = 7 ∨ u n % 10 = 9 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
    | m + 8 => have := ih (m + 4) (by omega); have := ih m (by omega); simp only [u]; omega

private lemma a_eq (n : ℕ) (hn : n ≠ 2) : a n = u n := by
  have hle : e n ≤ n := by unfold e; split_ifs <;> omega
  have hq : (base ^ n).re = (u n : ℚ) / ((2 ^ (n - e n) * 5 ^ n : ℤ) : ℚ) := by
    rw [bp, closed]; push_cast
    rw [show (10 : ℚ) ^ n = 2 ^ e n * (2 ^ (n - e n) * 5 ^ n) by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hle, ← mul_pow]; norm_num]
    field_simp
  unfold a; rw [hq]
  refine Rat.num_div_eq_of_coprime (by positivity) (Int.isCoprime_iff_gcd_eq_one.mp ?_)
  have hm := umod n
  apply IsCoprime.mul_right <;> apply IsCoprime.pow_right
  · exact ⟨1, -(u n / 2), by omega⟩
  · rcases (show u n % 5 = 1 ∨ u n % 5 = 2 ∨ u n % 5 = 3 ∨ u n % 5 = 4 by omega) with h | h | h | h
    · exact ⟨1, -(u n / 5), by omega⟩
    · exact ⟨3, -(3 * (u n / 5) + 1), by omega⟩
    · exact ⟨2, -(2 * (u n / 5) + 1), by omega⟩
    · exact ⟨4, -(4 * (u n / 5) + 3), by omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a124869.main := by
  have hrec : ∀ n, 10 < n → a n = 14 * a (n - 4) - 625 * a (n - 8) := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    rw [a_eq _ (by omega), a_eq _ (by omega), a_eq _ (by omega),
      show m + 11 = (m + 3) + 8 by omega, show m + 3 + 8 - 4 = m + 3 + 4 by omega, show m + 3 + 8 - 8 = m + 3 by omega]
    simp only [u]
  refine ⟨hrec, ?_⟩
  have a2 : a 2 = -2 := by
    unfold a; rw [bp, show ((P 2).1 : ℚ) / 10 ^ 2 = ((-2 : ℤ) : ℚ) / ((25 : ℤ) : ℚ) by simp [P]; norm_num]
    exact Rat.num_div_eq_of_coprime (by norm_num) (by decide)
  rw [show ((1 - C 8 * X ^ 2 + C 25 * X ^ 4) * (1 + C 8 * X ^ 2 + C 25 * X ^ 4) : ℚ⟦X⟧) =
    1 - C 14 * X ^ 4 + C 625 * X ^ 8 by simp only [map_ofNat]; ring]
  ext n
  simp only [add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul, coeff_X_pow_mul',
    series, coeff_mk, coeff_one, coeff_X, coeff_X_pow]
  by_cases hn : 10 < n
  · rw [if_pos (by omega), if_pos (by omega)]
    simp (disch := omega) [if_neg]
    rw [hrec n hn]; push_cast; ring
  · interval_cases n <;> simp [a2, a_eq, u] <;> norm_num
