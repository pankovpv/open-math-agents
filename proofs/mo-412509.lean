import OMAStatements.S_mo_412509

open scoped ContDiff Matrix Matrix.Norms.Elementwise

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412509.main) := by
  intro claim
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  let fam (t : ℝ) := expNegInvGlue (-t) • A + expNegInvGlue t • B
  have hsym : ∀ t, (fam t).IsSymm := fun t =>
    ((Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl).smul _).add
      ((Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl).smul _)
  have hsm : ContDiff ℝ ∞ fam :=
    ((expNegInvGlue.contDiff.comp contDiff_id.neg).smul_const A).add (expNegInvGlue.contDiff.smul_const B)
  obtain ⟨U, S, hU, hS, hM, hUdiff, _⟩ := claim 2 fam hsm hsym
  have hUtU t : (U t)ᵀ * U t = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).1 (hU t)
  have hUUt : U 0 * (U 0)ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).1 (hU 0)
  have hrot : ∀ {s : Set ℝ} {X : Matrix (Fin 2) (Fin 2) ℝ}, 0 ∈ closure s →
      (∀ t ∈ s, ∃ c : ℝ, c ≠ 0 ∧ c • X = fam t) → ((U 0)ᵀ * X * U 0).IsDiag := by
    intro s X hs hX i j hij
    have hc : Continuous fun Q : Matrix (Fin 2) (Fin 2) ℝ => (Qᵀ * X * Q) i j :=
      ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id).matrix_elem i j
    refine (hc.continuousAt.comp hUdiff.continuousAt).continuousWithinAt.eq_const_of_mem_closure hs fun t ht => ?_
    obtain ⟨c, hc0, hce⟩ := hX t ht
    have hrot' : c • ((U t)ᵀ * X * U t) = S t := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, hce, hM t]
      calc (U t)ᵀ * (U t * S t * (U t)ᵀ) * U t
          = ((U t)ᵀ * U t) * S t * ((U t)ᵀ * U t) := by simp only [mul_assoc]
        _ = S t := by simp [hUtU t]
    have he := congrArg (fun E : Matrix (Fin 2) (Fin 2) ℝ => E i j) hrot'
    change c * ((U t)ᵀ * X * U t) i j = S t i j at he
    rw [hS t hij] at he
    exact (mul_eq_zero.1 he).resolve_left hc0
  have hA := hrot (s := Set.Iio 0) (X := A) (by rw [closure_Iio]; exact Set.self_mem_Iic) fun t ht =>
    ⟨expNegInvGlue (-t), (expNegInvGlue.pos_of_pos (neg_pos.2 ht)).ne',
      by simp [fam, expNegInvGlue.zero_of_nonpos ht.le]⟩
  have hB := hrot (s := Set.Ioi 0) (X := B) (by rw [closure_Ioi]; exact Set.self_mem_Ici) fun t ht =>
    ⟨expNegInvGlue t, (expNegInvGlue.pos_of_pos ht).ne',
      by simp [fam, expNegInvGlue.zero_of_nonpos (neg_nonpos.2 ht.le)]⟩
  have hcomm : Commute ((U 0)ᵀ * A * U 0) ((U 0)ᵀ * B * U 0) := by
    simpa only [hA.diagonal_diag, hB.diagonal_diag] using
      Matrix.commute_diagonal ((U 0)ᵀ * A * U 0).diag ((U 0)ᵀ * B * U 0).diag
  have hAB : A * B = B * A := by
    have rest (P R : Matrix (Fin 2) (Fin 2) ℝ) : U 0 * (((U 0)ᵀ * P * U 0) * ((U 0)ᵀ * R * U 0)) * (U 0)ᵀ = P * R := by
      calc _ = (U 0 * (U 0)ᵀ) * P * (U 0 * (U 0)ᵀ) * R * (U 0 * (U 0)ᵀ) := by simp only [mul_assoc]
        _ = P * R := by simp [hUUt]
    rw [← rest A B, hcomm.eq, rest B A]
  have h01 := congrArg (fun E : Matrix (Fin 2) (Fin 2) ℝ => E 0 1) hAB
  norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
