import OMAStatements.S_oeis_a253062
import Mathlib

open OMA.S_oeis_a253062 PowerSeries

private def c (i : ℕ) : ℕ := if i = 1 then 23 else if i = 2 then 33 else 47

private lemma F (i k : ℕ) : 2 * (f k i : ℤ) + 1 = c i * 3 ^ k := by
  have h : f k i = (c i * 3 ^ k - 1) / 2 := by by_cases h1 : i = 1 <;> by_cases h2 : i = 2 <;> simp [f, c, h1, h2]
  have ho : Odd (c i) := by by_cases h1 : i = 1 <;> by_cases h2 : i = 2 <;> simp [c, h1, h2] <;> decide
  rw [h]; exact_mod_cast (by obtain ⟨t, ht⟩ := ho.mul (Odd.pow (by decide : Odd 3) : Odd (3 ^ k)); omega : 2 * ((c i * 3 ^ k - 1) / 2) + 1 = c i * 3 ^ k)

private lemma hrec (n : ℕ) (hn : 11 ≤ n) : (a n : ℤ) = a (n - 1) + 3 * a (n - 3) - 3 * a (n - 4) := by
  by_cases h14 : n ≤ 13
  · interval_cases n <;> decide +kernel
  · have ha (m : ℕ) (hm : 10 ≤ m) : a m = g m := by obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩; rfl
    have G0 (u : ℕ) : 2 * (g (3 * u + 12) : ℤ) + 1 = c 3 * 3 ^ (u + 1) := by
      rw [show g (3 * u + 12) = f (u + 1) 3 by simp [g, show (3 * u + 12) % 3 = 0 by omega, show (3 * u + 9) / 3 - 2 = u + 1 by omega]]; exact F 3 _
    have G1 (u : ℕ) : 2 * (g (3 * u + 10) : ℤ) + 1 = c 1 * 3 ^ (u + 1) := by
      rw [show g (3 * u + 10) = f (u + 1) 1 by simp [g, show (3 * u + 10) % 3 = 1 by omega, show (3 * u + 9) / 3 - 2 = u + 1 by omega]]; exact F 1 _
    have G2 (u : ℕ) : 2 * (g (3 * u + 11) : ℤ) + 1 = c 2 * 3 ^ (u + 1) := by
      rw [show g (3 * u + 11) = f (u + 1) 2 by simp [g, show (3 * u + 11) % 3 = 2 by omega, show (3 * u + 9) / 3 - 2 = u + 1 by omega]]; exact F 2 _
    obtain ⟨u, rfl | rfl | rfl⟩ : ∃ u, n = 3 * u + 14 ∨ n = 3 * u + 15 ∨ n = 3 * u + 16 := ⟨(n - 14) / 3, by omega⟩
    · simp [ha] <;> try omega
      rw [show 3 * u + 13 = 3 * (u + 1) + 10 by omega, show 3 * u + 14 = 3 * (u + 1) + 11 by omega]
      have := G2 (u + 1); have := G1 (u + 1); have := G2 u; have := G1 u; simp [pow_succ, c] at *; omega
    · simp [ha] <;> try omega
      rw [show 3 * u + 14 = 3 * (u + 1) + 11 by omega, show 3 * u + 15 = 3 * (u + 1) + 12 by omega]
      have := G0 (u + 1); have := G2 (u + 1); have := G0 u; have := G2 u; simp [pow_succ, c] at *; omega
    · simp [ha] <;> try omega
      rw [show 3 * u + 15 = 3 * (u + 1) + 12 by omega, show 3 * u + 13 = 3 * (u + 1) + 10 by omega, show 3 * u + 16 = 3 * (u + 2) + 10 by omega]
      have := G1 (u + 2); have := G0 (u + 1); have := G1 (u + 1); have := G0 u; simp [pow_succ, c] at *; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a253062.main := by
  refine ⟨hrec, ?_⟩
  let A : ℤ⟦X⟧ := mk fun n => (a n : ℤ)
  have hL : A * ((X - 1) * (3 * X ^ 3 - 1)) = A - A * X ^ 1 - C (3 : ℤ) * (A * X ^ 3) + C (3 : ℤ) * (A * X ^ 4) := by
    rw [map_ofNat C 3]; ring
  rw [show mk (fun n => (a n : ℤ)) = A from rfl, hL,
    show (-X ^ 2 * (X ^ 8 - X ^ 7 + X ^ 6 - X ^ 5 + X ^ 4 + X ^ 3 - X ^ 2 - X - 1) : ℤ⟦X⟧) =
      X ^ 2 + X ^ 3 + X ^ 4 - X ^ 5 - X ^ 6 + X ^ 7 - X ^ 8 + X ^ 9 - X ^ 10 by ring]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', A, coeff_mk, coeff_X_pow]
  by_cases hn : n ≤ 14
  · interval_cases n <;> simp [a, g, f]
  · have := hrec n (by omega)
    simp (disch := omega) [if_pos, if_neg]
    omega
