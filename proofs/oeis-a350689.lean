import OMAStatements.S_oeis_a350689

open Matrix Polynomial OMA.S_oeis_a350689

private def u (i : ℕ) : Fin 3 → ℚ := ![1, -(i / 2 : ℕ), 1 - (i % 2 : ℕ)]
private def v (j : ℕ) : Fin 3 → ℚ := ![(j / 2 : ℕ), 1, (j % 2 : ℕ)]
private def A (n : ℕ) : Matrix (Fin n) (Fin 3) ℚ := fun i => u i.val
private def B (n : ℕ) : Matrix (Fin 3) (Fin n) ℚ := fun i j => v j.val i
private def pSum (n : ℕ) : Matrix (Fin 3) (Fin 3) ℚ := fun i j => ∑ t ∈ Finset.range n, v t i * u t j
private def eSum (t : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![t * (t - 1), -t * (t - 1) * (2 * t - 1) / 3, t * (t - 1) / 2; 2 * t, -t * (t - 1), t; t, -t * (t - 1) / 2, 0]

theorem OMA.solution : type_of% @OMA.S_oeis_a350689.main := by
  have fac (n : ℕ) : M n = A n * B n := by
    ext i j
    have hi : (i.val : ℚ) = 2 * ((i.val / 2 : ℕ) : ℚ) + (i.val % 2 : ℕ) := by exact_mod_cast (show i.val = 2 * (i.val / 2) + i.val % 2 by omega)
    have hj : (j.val : ℚ) = 2 * ((j.val / 2 : ℕ) : ℚ) + (j.val % 2 : ℕ) := by exact_mod_cast (show j.val = 2 * (j.val / 2) + j.val % 2 by omega)
    have hf : ⌊(((j.val : ℚ) + 1) - ((i.val : ℚ) + 1) + 1) / 2⌋ = (j.val / 2 : ℕ) - (i.val / 2 : ℕ) + (1 - (i.val % 2 : ℕ)) * (j.val % 2 : ℕ) := by
      apply Int.floor_eq_iff.mpr; simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_natCast]
      rcases (show i.val % 2 = 0 ∨ i.val % 2 = 1 by omega) with h | h <;>
        rcases (show j.val % 2 = 0 ∨ j.val % 2 = 1 by omega) with g | g <;>
        rw [h] at hi <;> rw [g] at hj <;> rw [h, g] <;> norm_num at hi hj ⊢ <;> constructor <;> linarith
    change ((⌊(((j.val : ℚ) + 1) - ((i.val : ℚ) + 1) + 1) / 2⌋ : ℤ) : ℚ) = ∑ t : Fin 3, u i.val t * v j.val t
    rw [hf]; simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_natCast]; simp [u, v, Fin.sum_univ_succ]; ring
  have evC (t : ℕ) : pSum (2 * t) = eSum t := by
    induction t with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> norm_num [pSum, eSum]
    | succ t ih =>
      ext i j; have h := congrFun (congrFun ih i) j
      change (∑ k ∈ Finset.range (2 * t), v k i * u k j) = _ at h
      change (∑ k ∈ Finset.range (2 * (t + 1)), v k i * u k j) = _
      rw [show 2 * (t + 1) = 2 * t + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, h]
      fin_cases i <;> fin_cases j <;> simp [u, v, eSum, Nat.mul_comm 2 t] <;> ring_nf <;> simp only [show (1 + t * 2) / 2 = t by omega] <;> ring
  have sw (n : ℕ) : B n * A n = pSum n := by ext i j; exact Fin.sum_univ_eq_sum_range (fun t => v t i * u t j) n
  intro n hn
  refine ⟨?_, fun k hk => by
    unfold extTrace; split
    next hn' =>
      rw [fac, Matrix.charpoly_mul_comm_of_le (A n) (B n) (by simpa using (show 3 ≤ n by omega))]
      simp [coeff_X_pow_mul', show ¬ n - 3 ≤ n - k by omega]
    next => rfl⟩
  by_cases h : 3 ≤ n
  · rw [extTrace, if_pos h, fac, Matrix.charpoly_mul_comm_of_le (A n) (B n) (by simpa using h), sw]
    simp only [coeff_X_pow_mul', Fintype.card_fin, Nat.le_refl, if_true, Nat.sub_self]
    rw [show (-1 : ℚ) ^ 3 * (pSum n).charpoly.coeff 0 = (pSum n).det by rw [Matrix.det_eq_sign_charpoly_coeff]; simp]
    let t := n / 2
    have ht : (1 : ℚ) ≤ t := by exact_mod_cast (show 1 ≤ t by dsimp [t]; omega)
    have hs : (0 : ℚ) ≤ (t : ℚ) ^ 2 - 1 := by nlinarith [sq_nonneg ((t : ℚ) - 1)]
    rcases (show n = 2 * t ∨ n = 2 * t + 1 by dsimp [t]; omega) with he | ho
    · have hd : (pSum (2 * t)).det = -((t : ℚ) ^ 3 * ((t : ℚ) ^ 2 - 1) / 6) := by rw [evC, Matrix.det_fin_three]; simp [eSum]; ring
      rw [he, hd, abs_neg, abs_of_nonneg (by positivity)]; simp [a, pow_mul]; ring
    · have hod : pSum (2 * t + 1) = eSum t + Matrix.of fun i j => v (2 * t) i * u (2 * t) j := by
        ext i j; change (∑ k ∈ Finset.range (2 * t + 1), v k i * u k j) = _
        rw [Finset.sum_range_succ]; exact congrArg (· + v (2 * t) i * u (2 * t) j) (congrFun (congrFun (evC t) i) j)
      have hd : (pSum (2 * t + 1)).det = -((2 * (t : ℚ) + 1) * (t : ℚ) ^ 2 * (t + 1 : ℚ) ^ 2 / 12) := by
        rw [hod, Matrix.det_fin_three]; simp [eSum, Matrix.add_apply, u, v, Nat.mul_comm 2 t]; ring
      rw [ho, hd, abs_neg, abs_of_nonneg (by positivity)]; simp [a, pow_succ (a := (-1 : ℚ)) (2 * t), pow_mul]; ring
  · obtain rfl : n = 2 := by omega
    norm_num [extTrace, a]
