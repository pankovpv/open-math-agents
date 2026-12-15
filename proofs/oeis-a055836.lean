import OMAStatements.S_oeis_a055836

/-!
# Mathar's recurrence for A055836

With `D = 1 - X - X²` and `F = 1/D`, column `k+1` has generating series
`X^(k+2) (1+X) F^(k+2)`. For `n ≥ 3`, the recurrence is the coefficient
of degree `m = n+1` in `X G' - m G`, where `G = R(n) F^n`.
-/

open PowerSeries OMA.S_oeis_a055836 in
theorem OMA.solution : type_of% @OMA.S_oeis_a055836.main := by
  intro m hm
  rcases m with _ | _ | _ | k
  · omega
  · omega
  · decide
  let D : PowerSeries ℤ := 1 - X - X ^ 2
  let col (j : ℕ) : PowerSeries ℤ := mk fun r => (T r j : ℤ)
  let F := col 0
  have hrec (j : ℕ) : D * col j = match j with | 0 => 1 | 1 => X * F - X | j + 2 => X * col (j + 1) := by
    ext r
    simp only [D, sub_mul, one_mul, pow_two, mul_assoc]
    rcases r with _ | _ | r <;> rcases j with _ | _ | j <;>
      simp [map_sub, coeff_succ_X_mul, coeff_zero_X_mul, coeff_one, coeff_X, col, F, T, Nat.cast_add] <;> ring
  have hinv : D * F = 1 := hrec 0
  have hcol : ∀ j, col (j + 1) = X ^ (j + 2) * ((1 + X) * F ^ (j + 2)) := by
    intro j; induction j with
    | zero =>
      have h := hrec 1
      dsimp only [D] at h hinv
      linear_combination F * h + (X * F - col 1) * hinv
    | succ j ih =>
      have h := hrec (j + 2); dsimp only at h; rw [ih] at h
      rw [pow_succ X, pow_succ F]
      linear_combination F * h - col (j + 2) * hinv
  have ha (j : ℕ) : a (j + 1) = coeff (j + 2) ((1 + X) * F ^ (j + 2)) := by
    rw [a, ← show coeff (2 * (j + 1) + 2) (col (j + 1)) = _ from coeff_mk _ _,
      hcol, show 2 * (j + 1) + 2 = (j + 2) + (j + 2) by omega, coeff_X_pow_mul]
  have hdF : derivative ℤ F = (1 + 2 * X) * F ^ 2 := by
    have h := congrArg (derivative ℤ) hinv
    dsimp only [D] at h hinv
    simp [Derivation.leibniz, smul_eq_mul] at h
    linear_combination F * h - derivative ℤ F * hinv
  let n : ℤ := k + 3
  let c1 := 5 * n * (n + 1) * (7 * n - 5)
  let c2 := -n * (154 * n ^ 2 + 2 * n - 77)
  let c3 := -3 * (3 * n - 4) * (7 * n + 2) * (3 * n - 2)
  let R : PowerSeries ℤ := C (-5 * n * (7 * n - 5) * (n - 1)) +
    C ((49 * n ^ 2 + 7 * n - 27) * (n - 1)) * X + C (182 * n ^ 3 - 270 * n ^ 2 + 31 * n + 48) * X ^ 2 +
    C (n * (2 * n - 1) * (7 * n + 2)) * X ^ 3 + C (-(3 * n - 2) * (7 * n - 8) * (7 * n + 2)) * X ^ 4 +
    C (-3 * (3 * n - 2) * (7 * n + 2) * (n - 1)) * X ^ 5
  have hcert : X * D * derivative ℤ R + (C n * X * (1 + 2 * X) - C (n + 1) * D) * R =
      C (n - 1) * (1 + X) * (C c1 + C c2 * X * D + C c3 * X ^ 2 * D ^ 2) := by
    simp only [R, D, c1, c2, c3, map_add (derivative ℤ), Derivation.leibniz, smul_eq_mul,
      derivative_pow, derivative_C, derivative_X, mul_zero, add_zero, zero_add]
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, map_one, Nat.cast_ofNat, Nat.reduceSub]
    ring
  have hsh (j : ℕ) : D * F ^ (j + 1) = F ^ j := by rw [pow_succ F, mul_left_comm, hinv, mul_one]
  let H (j : ℕ) := (1 + X) * F ^ j
  have hs : X * derivative ℤ (R * F ^ (k + 3)) - C (n + 1) * (R * F ^ (k + 3)) =
      C (n - 1) * (C c1 * H (k + 4) + X * (C c2 * H (k + 3)) + X ^ 2 * (C c3 * H (k + 2))) := by
    have h1 := hsh (k + 3)
    have h2 : D ^ 2 * F ^ (k + 4) = F ^ (k + 2) := by rw [pow_two, mul_assoc, h1, hsh]
    have hp : derivative ℤ (F ^ (k + 3)) = C n * F ^ (k + 4) * (1 + 2 * X) := by
      rw [derivative_pow, hdF]
      simp only [n, map_add, map_natCast, map_ofNat, Nat.cast_add, Nat.cast_ofNat, show k + 3 - 1 = k + 2 by omega]
      rw [show k + 4 = (k + 2) + 2 by omega, pow_add]; ring
    dsimp only [H]
    rw [Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    linear_combination F ^ (k + 4) * hcert +
      (C (n - 1) * (1 + X) * C c2 * X - X * derivative ℤ R + C (n + 1) * R) * h1 +
      (C (n - 1) * (1 + X) * C c3 * X ^ 2) * h2
  have h := congrArg (coeff (k + 4)) hs
  simp only [map_sub (coeff _), map_add (coeff _), coeff_C_mul, coeff_succ_X_mul,
    pow_two X, mul_assoc X X, coeff_derivative, Nat.cast_add, Nat.cast_ofNat] at h
  have hrec0 : c1 * a (k + 3) + c2 * a (k + 2) + c3 * a (k + 1) = 0 := by
    rw [ha (k + 2), ha (k + 1), ha k, show k + 2 + 2 = k + 4 by omega, show k + 1 + 2 = k + 3 by omega]
    have he : (n - 1) * (c1 * coeff (k + 4) (H (k + 4)) + c2 * coeff (k + 3) (H (k + 3)) +
        c3 * coeff (k + 2) (H (k + 2))) = 0 := by
      rw [show k + 3 + 1 = k + 4 by omega] at h
      dsimp only [n, H] at h ⊢; linear_combination -h
    exact (mul_eq_zero.mp he).resolve_left (by dsimp only [n]; omega)
  simp only [show k + 1 + 1 + 1 - 1 = k + 2 by omega, show k + 1 + 1 + 1 - 2 = k + 1 by omega,
    show k + 1 + 1 + 1 = k + 3 by omega, Nat.cast_add, Nat.cast_ofNat]
  dsimp only [c1, c2, c3, n] at hrec0
  linear_combination hrec0
