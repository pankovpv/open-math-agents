import OMAStatements.S_oeis_a236327
import Mathlib

open OMA.S_oeis_a236327 PowerSeries

private lemma cp (p : Fin 5 → ℤ) (k : ℕ) : ctr p (k + 10) = ctr p k := by
  unfold ctr; congr 1; apply Fin.ext; dsimp; omega

private lemma sp (p : Fin 5 → ℤ) (s : ℤ) (k : ℕ) : start (ctr p) s (k + 10) = start (ctr p) s k := by
  induction k with
  | zero => norm_num [start, ctr]; ring
  | succ k ih => change 2 * ctr p (k + 10) - start (ctr p) s (k + 10) = _; rw [ih, cp]; rfl

private lemma rp (k : ℕ) : radius (k + 10) = radius k := by simp only [radius, sp, cp]

private lemma rm (q r : ℕ) : radius (10 * q + r) = radius r := by
  induction q with | zero => simp | succ q ih => rw [show 10 * (q + 1) + r = 10 * q + r + 10 by ring, rp, ih]

private abbrev P (k : ℕ) := radius k ≠ 0
private def t (j : ℕ) := if j < 2 then 2 * j else j + 2
private def f (i : ℕ) := radius (t (i % 8))

private lemma ctp (k : ℕ) : Nat.count P (k + 10) = Nat.count P k + 8 := by
  induction k with
  | zero => decide +kernel
  | succ k ih => rw [show k + 1 + 10 = (k + 10) + 1 by omega, Nat.count_succ, Nat.count_succ P k, ih]; simp only [P, rp]; omega

private lemma rnz (i : ℕ) : radius (nz i) = f i := by
  have ctm : ∀ q r, Nat.count P (10 * q + r) = 8 * q + Nat.count P r := fun q r => by
    induction q with | zero => simp | succ q ih => rw [show 10 * (q + 1) + r = 10 * q + r + 10 by ring, ctp, ih]; ring
  have fc (j : ℕ) (hj : j < 8) : P (t j) ∧ Nat.count P (t j) = j := by interval_cases j <;> decide +kernel
  obtain ⟨hp, hc⟩ := fc (i % 8) (by omega)
  have hn := Nat.nth_count (by simpa [P, rm] using hp : P (10 * (i / 8) + t (i % 8)))
  rw [ctm, hc, Nat.div_add_mod] at hn; rw [nz, hn, rm]; rfl

private lemma af (n : ℕ) : a n = 2 * (n : ℤ) + 9 * ((n / 4 : ℕ) : ℤ) + 9 * (((n + 1) / 4 : ℕ) : ℤ) + 4 * (((n + 2) / 4 : ℕ) : ℤ) := by
  have ae (m : ℕ) : a m = ∑ i ∈ Finset.range (2 * m), f i := by simp [a, rnz]
  have ast (m : ℕ) : a (m + 4) = a m + 30 := by
    rw [ae, ae, show 2 * (m + 4) = 8 + 2 * m by ring, Finset.sum_range_add,
      show ∑ i ∈ Finset.range 8, f i = 30 by decide +kernel, add_comm]
    simp [f, Nat.add_comm 8]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 4
    · interval_cases n <;> rw [ae] <;> decide +kernel
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      rw [ast, ih m (by omega)]; push_cast; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a236327.main := by
  have r6 : ∀ n, 6 ≤ n → a n = a (n - 1) + a (n - 4) - a (n - 5) := fun n hn => by
    have := af n; have := af (n - 1); have := af (n - 4); have := af (n - 5); omega
  refine ⟨fun _ _ _ => ⟨10, by decide, fun _ => ⟨sp _ _ _, cp _ _, by omega⟩⟩, r6, ?_, fun n _ => af n⟩
  rw [show ((X - 1) ^ 2 * (X + 1) * (X ^ 2 + 1) : ℚ⟦X⟧) = X ^ 5 - X ^ 4 - X ^ 1 + 1 by ring,
    show (X * (11 * X ^ 3 + 11 * X ^ 2 + 6 * X + 2) : ℚ⟦X⟧) = C 2 * X ^ 1 + C 6 * X ^ 2 + C 11 * X ^ 3 + C 11 * X ^ 4 by
      simp only [map_ofNat]; ring]
  ext n; simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow', coeff_mk, coeff_C]
  by_cases hn : n ≤ 5
  · interval_cases n <;> norm_num [af]
  · simp (disch := omega) only [if_pos, if_neg, add_zero]; rw [r6 n (by omega)]; push_cast; ring
