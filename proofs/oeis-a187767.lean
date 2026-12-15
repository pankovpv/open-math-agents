import OMAStatements.S_oeis_a187767
import Mathlib

-- Problem: A187767, the conjectured recurrence a(1) = 0, a(n) = 2^(n-1)-1 (n odd), 2^(n-1)+a(n/2) (n even).
-- Upstream: formal-conjectures statements/oeis-a187767.lean:0 (declaration OMA.S_oeis_a187767.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! `cyclicPatternCount n = P(n) - 1` with `P = zeta * (oddTerms mu * binaryWords)`. Since
`zeta = (1 - delta_2)^(-1) * oddTerms zeta` and `oddTerms zeta * oddTerms mu = 1`, one gets
`P(n) - [2 | n] P(n/2) = 2^(n-1)` for `n >= 1`, which gives all three claims.
The lemmas below up to `recurrence` are reused, with only the namespace changed, from the merged
proof `proofs/oeis-a127804.lean` on main (the definitions `oddTerms`, `binaryWords` and
`cyclicPatternCount` of the two statements are identical). -/

open OMA.S_oeis_a187767 ArithmeticFunction Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a187767.main := by
  let Z : ArithmeticFunction ℤ := zeta
  let delta : ArithmeticFunction ℤ := ⟨fun n => if n = 2 then 1 else 0, by simp⟩
  let P := Z * (oddTerms moebius * binaryWords)
  have hda (f : ArithmeticFunction ℤ) (n : ℕ) : (delta * f) n = if 2 ∣ n then f (n / 2) else 0 := by
    rw [mul_apply]
    by_cases hz : n = 0
    · simp [hz]
    by_cases hn : 2 ∣ n
    · rw [if_pos hn, sum_eq_single (2, n / 2)]
      · simp [delta]
      · rintro ⟨a, b⟩ hab hne
        have h : a * b = n := (Nat.mem_divisorsAntidiagonal.mp hab).1
        have ha : a ≠ 2 := by rintro rfl; exact hne (by congr 1; omega)
        simp [delta, ha]
      · intro h; exact (h (Nat.mem_divisorsAntidiagonal.mpr ⟨by dsimp; omega, hz⟩)).elim
    · rw [if_neg hn]; exact sum_eq_zero fun ⟨a, b⟩ hab => by
        have h : a * b = n := (Nat.mem_divisorsAntidiagonal.mp hab).1
        have ha : a ≠ 2 := by rintro rfl; exact hn ⟨b, h.symm⟩
        simp [delta, ha]
  have hom (f g : ArithmeticFunction ℤ) : oddTerms (f * g) = oddTerms f * oddTerms g := by
    ext n; show (if Odd n then (f * g) n else 0) = (oddTerms f * oddTerms g) n
    rw [mul_apply, mul_apply]
    split_ifs with hn
    · exact sum_congr rfl fun ⟨a, b⟩ hab => by
        have h : a * b = n := (Nat.mem_divisorsAntidiagonal.mp hab).1
        rw [← h, Nat.odd_mul] at hn; simp [oddTerms, hn.1, hn.2]
    · exact (sum_eq_zero fun ⟨a, b⟩ hab => by
        have h : a * b = n := (Nat.mem_divisorsAntidiagonal.mp hab).1
        rw [← h, Nat.odd_mul] at hn
        by_cases ha : Odd a
        · simp [oddTerms, show ¬ Odd b from fun hb => hn ⟨ha, hb⟩]
        · simp [oddTerms, ha]).symm
  have hoz : (1 - delta) * Z = oddTerms Z := by
    ext n; change ((1 - delta) * Z) n = if Odd n then Z n else 0
    rw [sub_mul, one_mul]; change Z n - (delta * Z) n = _; rw [hda]
    by_cases hz : n = 0
    · simp [hz]
    by_cases h : 2 ∣ n
    · simp [h, show ¬ Odd n by rw [Nat.odd_iff]; omega, Z, ArithmeticFunction.natCoe_apply,
        zeta_apply_ne hz, zeta_apply_ne (show n / 2 ≠ 0 by omega)]
    · simp [h, show Odd n by rw [Nat.odd_iff]; omega]
  have hrec (n : ℕ) : P n - (if 2 ∣ n then P (n / 2) else 0) = binaryWords n := by
    have hinv : oddTerms Z * oddTerms moebius = 1 := by
      rw [← hom, coe_zeta_mul_moebius]
      ext k; by_cases hk : k = 1 <;> simp [oddTerms, one_apply, hk]
    have h : (1 - delta) * P = binaryWords := by
      dsimp only [P]; rw [← mul_assoc, hoz, ← mul_assoc, hinv, one_mul]
    have eq := congrArg (fun f : ArithmeticFunction ℤ => f n) h
    rw [sub_mul, one_mul] at eq; change P n - (delta * P) n = _ at eq; rwa [hda] at eq
  have hce (n : ℕ) : cyclicPatternCount n = P n - 1 := by
    dsimp only [P]; unfold cyclicPatternCount; rw [coe_zeta_mul_apply]
  have hbw (n : ℕ) (hn : 1 ≤ n) : binaryWords n = (2 : ℤ) ^ (n - 1) := by simp [binaryWords, show n ≠ 0 by omega]
  refine ⟨?_, fun n hn ho => ?_, fun n hn he => ?_⟩
  · have e := hrec 1; rw [if_neg (by norm_num), sub_zero, hbw 1 le_rfl] at e; rw [hce, e]; norm_num
  · have e := hrec n; rw [if_neg (Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp ho)), sub_zero, hbw n hn] at e; rw [hce, e]
  · have e := hrec n; rw [if_pos (even_iff_two_dvd.mp he), hbw n hn] at e; rw [hce, hce]; linarith
