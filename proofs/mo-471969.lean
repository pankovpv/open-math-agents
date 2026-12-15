import OMAStatements.S_mo_471969

open Matrix

private def masks : Fin 15 → ℕ :=
  ![3086, 25345, 19009, 5505, 5728, 3472, 24724, 12392, 18474, 12310, 24633, 12581, 19096, 3778, 5446]

private def adj : Matrix (Fin 15) (Fin 15) ℤ :=
  Matrix.of fun i j => if (masks i).testBit j.val then 1 else 0

private def wit : Matrix (Fin 15) (Fin 15) ℤ := !![
  0, -1, 1, 1, -1, -1, -1, -1, -1, 0, 2, 1, 0, 1, 0;
  -1, 0, -1, 0, -1, -1, -1, -1, 1, 1, 1, 0, 0, 2, 1;
  1, -1, 0, -1, 0, -1, 1, -1, -1, -1, 0, 2, 1, 0, 1;
  1, 0, -1, 0, -1, -1, -1, 1, -1, -1, 1, 0, 2, 0, 1;
  -1, -1, 0, -1, 0, 1, -1, -1, -1, 1, 2, 0, 1, 0, 1;
  -1, -1, -1, -1, 1, 0, 0, -1, 1, -1, 1, 2, 0, 1, 0;
  -1, -1, 1, -1, -1, 0, 0, 1, -1, -1, 1, 0, 0, 1, 2;
  -1, -1, -1, 1, -1, -1, 1, 0, 0, -1, 0, 1, 1, 2, 0;
  -1, 1, -1, -1, -1, 1, -1, 0, 0, -1, 0, 1, 1, 0, 2;
  0, 1, -1, -1, 1, -1, -1, -1, -1, 0, 0, 1, 2, 1, 0;
  2, 1, 0, 1, 2, 1, 1, 0, 0, 0, 0, -2, -2, -1, -1;
  1, 0, 2, 0, 0, 2, 0, 1, 1, 1, -2, 0, -1, -1, -2;
  0, 0, 1, 2, 1, 0, 0, 1, 1, 2, -2, -1, 0, -2, -1;
  1, 2, 0, 0, 0, 1, 1, 2, 0, 1, -1, -1, -2, 0, -2;
  0, 1, 1, 1, 1, 0, 2, 0, 2, 0, -1, -2, -1, -2, 0]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471969.main) := by
  intro h
  have hbits : (∀ i j, adj i j = adj j i) ∧ (∀ i, adj i i = 0) ∧ (∀ i, wit i i = 0) :=
    ⟨fun i j => by fin_cases i <;> fin_cases j <;> rfl, by decide, by decide⟩
  have hprodZ : adj * wit = (4 : ℤ) • 1 := by
    have hp : ∀ i j, (adj * wit) i j = if i = j then 4 else 0 := by decide
    ext i j; simp [hp, Matrix.one_apply]
  let f := Int.castRingHom ℝ
  let A := f.mapMatrix adj
  let H := f.mapMatrix wit
  have hprod : A * H = (4 : ℝ) • 1 := by
    change f.mapMatrix adj * f.mapMatrix wit = _
    rw [← map_mul, hprodZ]; ext i j
    change f ((4 : ℤ) * (1 : Matrix (Fin 15) (Fin 15) ℤ) i j) = (4 : ℝ) * (1 : Matrix (Fin 15) (Fin 15) ℝ) i j
    by_cases he : i = j <;> simp [Matrix.one_apply, he]
  have hdet : A.det ≠ 0 := fun hd => by
    have e := congrArg Matrix.det hprod
    rw [Matrix.det_mul, hd, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at e
    norm_num at e
  obtain ⟨i, hi⟩ := h 15 (by decide) A
    (Matrix.IsSymm.ext fun i j => congrArg f (hbits.1 _ _))
    (fun i j => by change f (if (masks i).testBit j.val then 1 else 0) = 0 ∨ f (if (masks i).testBit j.val then 1 else 0) = 1; split_ifs <;> simp)
    (fun i => by change f (adj i i) = 0; rw [hbits.2.1 i, map_zero]) hdet
  have e : (4 : ℝ) • A.adjugate = A.det • H := by
    rw [← mul_one ((4 : ℝ) • A.adjugate), smul_mul_assoc, ← mul_smul_comm, ← hprod, ← Matrix.mul_assoc,
      Matrix.adjugate_mul, smul_mul_assoc, one_mul]
  have v := congrArg (fun M : Matrix (Fin 15) (Fin 15) ℝ => M i i) e
  have hH : H i i = 0 := by change f (wit i i) = 0; rw [hbits.2.2 i, map_zero]
  change 4 * A.adjugate i i = A.det * H i i at v
  rw [hH, mul_zero] at v
  exact hi ((mul_eq_zero.1 v).resolve_left (by norm_num))
