import OMAStatements.S_oeis_a052182
import Mathlib

-- Original proof: @oh-meh. Sum reindexing and root-power simplification: @rgoldman73-dev.
open OMA.S_oeis_a052182 Finset Polynomial Matrix

private noncomputable def rp (n : ℕ) : ℤ[X] := ∑ i ∈ range n, C ((i : ℤ) + 1) * X ^ i

private lemma fdet {n : ℕ} [NeZero n] {z : ℂ} (hz : IsPrimitiveRoot z n) :
    (circulant (fun i : Fin n => (i.val : ℂ) + 1)).det =
      ∏ i : Fin n, eval (z ^ i.val) ((rp n).map (Int.castRingHom ℂ)) := by
  classical
  let r := fun i : Fin n => z ^ i.val
  let w := fun i : Fin n => eval (r i) ((rp n).map (Int.castRingHom ℂ))
  let V := vandermonde r
  have hV : V.det ≠ 0 := det_vandermonde_ne_zero_iff.mpr fun i j h => Fin.ext (hz.pow_inj i.isLt j.isLt h)
  have eig : V * circulant (fun i : Fin n => (i.val : ℂ) + 1) = diagonal w * V := by
    ext i j
    rw [diagonal_mul, Matrix.mul_apply]
    change (∑ k : Fin n, (r i) ^ k.val * (((k - j).val : ℂ) + 1)) = w i * (r i) ^ j.val
    have hu : (r i) ^ n = 1 := by dsimp [r]; rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    have ha (k : Fin n) : (r i) ^ (k + j).val = (r i) ^ k.val * (r i) ^ j.val := by
      rw [Fin.val_add, ← pow_eq_pow_mod _ hu, pow_add]
    rw [← Equiv.sum_comp (Equiv.addRight j) (fun k : Fin n => (r i) ^ k.val * (((k - j).val : ℂ) + 1))]
    change (∑ k : Fin n, (r i) ^ (k + j).val * ((((k + j) - j).val : ℂ) + 1)) = _
    simp only [add_sub_cancel_right, ha, w, rp, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, map_X, eval_finsetSum, eval_mul, eval_pow, eval_C, eval_X, Int.coe_castRingHom,
      Int.cast_add, Int.cast_one, Int.cast_natCast, ← Fin.sum_univ_eq_sum_range, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have h := congrArg Matrix.det eig
  rw [det_mul, det_mul, det_diagonal, mul_comm _ V.det] at h
  exact mul_left_cancel₀ hV h

theorem OMA.solution : type_of% @OMA.S_oeis_a052182.main := by
  classical
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let f := rp (m + 1)
  let g := (X ^ (m + 1) - C 1 : ℤ[X])
  have hw : weightedSum (m + 1) = X * f := by
    unfold weightedSum f rp
    rw [← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range, mul_sum]
    exact sum_congr rfl fun i _ => by push_cast; ring
  have hdeg : f.natDegree = m := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
        (natDegree_C_mul_X_pow_le ..).trans (Nat.le_of_lt_succ (mem_range.mp hi))
    · simp only [f, rp, finsetSum_coeff, coeff_C_mul_X_pow]; simp; omega
  have hne : f ≠ 0 := fun h => by simpa [f, rp, coeff_C_mul_X_pow] using congrArg (fun p : ℤ[X] => p.coeff 0) h
  have hg : g.natDegree = m + 1 := natDegree_X_pow_sub_C
  have hx : resultant X g 1 (m + 1) = -1 := by
    have h := resultant_X_sub_C_left g (m + 1) (0 : ℤ) hg.le
    rw [map_zero, sub_zero] at h; simpa [g] using h
  change (circulantMatrix (m + 1)).det = -resultant (weightedSum (m + 1)) g (weightedSum (m + 1)).natDegree g.natDegree
  rw [hw, natDegree_mul X_ne_zero hne, hg, resultant_mul_left _ _ _ _ hg.le, natDegree_X, hx,
    neg_one_mul, neg_neg, hdeg, resultant_comm f g m (m + 1), (Nat.even_mul_succ_self m).neg_one_pow (α := ℤ), one_mul]
  let φ := Int.castRingHom ℂ
  apply Int.cast_injective (α := ℂ)
  change φ (circulantMatrix (m + 1)).det = φ (resultant g f (m + 1) m)
  rw [circulantMatrix, det_transpose, RingHom.map_det, ← resultant_map_map]
  change ((circulant (fun i : Fin (m + 1) => (i.val : ℤ) + 1)).map φ).det = _
  rw [Matrix.map_circulant]
  have hz := Complex.isPrimitiveRoot_exp (m + 1) (Nat.succ_ne_zero _)
  have hmap : g.map φ = X ^ (m + 1) - C 1 := by simp [g]
  have rres {z : ℂ} (hz : IsPrimitiveRoot z (m + 1)) :
      resultant (X ^ (m + 1) - C 1) (f.map φ) (m + 1) m = ∏ i : Fin (m + 1), eval (z ^ i.val) (f.map φ) := by
    have he := resultant_eq_prod_eval (X ^ (m + 1) - C (1 : ℂ)) (f.map φ) m (natDegree_map_le.trans hdeg.le) (IsAlgClosed.splits _)
    rw [natDegree_X_pow_sub_C, (monic_X_pow_sub_C (1 : ℂ) (Nat.succ_ne_zero m)).leadingCoeff, one_pow, one_mul,
      ← nthRoots, hz.nthRoots_eq (one_pow _ : (1 : ℂ) ^ (m + 1) = 1), Multiset.map_map] at he
    rw [he, Fin.prod_univ_eq_prod_range (fun k => eval (z ^ k) (f.map φ))]; simp [Finset.prod]
  rw [hmap, rres hz]
  simpa [φ, f, Function.comp_def] using fdet hz
