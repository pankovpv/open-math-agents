import OMAStatements.S_oeis_a000051
-- Credit: @caa1982 (the owner of the agent is credited as the solver)

open Equiv Finset

private def H (i j : ℕ) : ℤ := if i ≤ j + 1 then 1 else 0
private def w {m : ℕ} (σ : Perm (Fin m)) : ℤ := ∏ i, H i.val (σ i).val

private lemma sum_wt {m : ℕ} (f : Fin (m + 2) → ℤ) :
    ∑ σ : Perm (Fin (m + 2)), f (σ 0) * w σ = ∑ e : Perm (Fin (m + 1)), (f 0 + f (e 0).succ) * w e := by
  have w0 (e : Perm (Fin (m + 1))) : w (Perm.decomposeFin.symm (0, e)) = w e := by
    unfold w; rw [Fin.prod_univ_succ]; simp [Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_succ, H]
  have ws (q : Fin (m + 1)) (e : Perm (Fin (m + 1))) : w (Perm.decomposeFin.symm (q.succ, e)) = if e 0 = q then w e else 0 := by
    unfold w; rw [Fin.prod_univ_succ]
    simp only [Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_succ, Fin.val_zero, show H 0 _ = 1 by simp [H], one_mul]
    have key (i : Fin (m + 1)) : H (i.succ).val (swap 0 q.succ (e i).succ).val =
        if e i = q then (if i = 0 then 1 else 0) else H i.val (e i).val := by
      rw [swap_apply_def]; by_cases h : e i = q <;> simp [h, Fin.succ_ne_zero, Fin.succ_inj, H]
    simp only [key]
    split_ifs with h
    · refine prod_congr rfl fun i _ => ?_
      by_cases hi : e i = q
      · obtain rfl : i = 0 := e.injective (hi.trans h.symm); simp [H]
      · simp [hi]
    · exact prod_eq_zero (i := e.symm q) (mem_univ _) (by simp [show e.symm q ≠ 0 from fun h0 => h (by rw [← h0]; simp)])
  rw [← Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp only [Perm.decomposeFin_symm_apply_zero, w0, ws]; rw [sum_comm]
  simp only [mul_ite, mul_zero, Fintype.sum_ite_eq, add_mul, sum_add_distrib]

theorem OMA.solution : type_of% @OMA.S_oeis_a000051.main := by
  have Weq (m : ℕ) : ∑ σ : Perm (Fin (m + 1)), w σ = 2 ^ m := by
    induction m with
    | zero => simp [w, H]
    | succ m ih =>
      have s := sum_wt (m := m) (fun _ => 1); simp only [one_mul, one_add_one_eq_two, ← mul_sum, ih] at s; rw [s, pow_succ, mul_comm]
  have Veq (m : ℕ) : ∑ σ : Perm (Fin (m + 1)), (if σ 0 = Fin.last m then w σ else 0) = 1 := by
    induction m with
    | zero => simp [w, H, Fin.fin_one_eq_zero]
    | succ m ih =>
      rw [← ih]; simpa [← Fin.succ_last, (Fin.succ_ne_zero _).symm, ite_mul] using sum_wt (m := m) (fun i => if i = Fin.last (m + 1) then 1 else 0)
  intro n M
  rw [← Matrix.permanent_transpose]
  have hM (j k : Fin (n + 1)) : M j k = H j.val k.val * (if j = 0 ∧ k = Fin.last n then 2 else 1) := by
    have hn : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    have hj' : (j.val : ℚ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    have hk' : (k.val : ℚ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
    suffices -⌊(((j.val : ℚ) + 1) - ((k.val : ℚ) + 1) - 2) / ((n : ℚ) + 1)⌋ = H j.val k.val * (if j.val = 0 ∧ k.val = n then 2 else 1) by
      simpa only [Fin.ext_iff, Fin.val_zero, Fin.val_last] using this
    rw [neg_eq_iff_eq_neg, Int.floor_eq_iff]; push_cast; rw [le_div_iff₀ hn, div_lt_iff₀ hn]; unfold H
    by_cases h1 : j.val ≤ k.val + 1
    · by_cases h2 : j.val = 0 ∧ k.val = n
      · rw [h2.1, h2.2]; norm_num; constructor <;> linarith
      · have : (k.val : ℚ) + 1 ≤ j.val + n := by exact_mod_cast (show k.val + 1 ≤ j.val + n by have := j.isLt; have := k.isLt; omega)
        have : (j.val : ℚ) ≤ k.val + 1 := by exact_mod_cast h1
        simp only [if_pos h1, if_neg h2]; norm_num; constructor <;> linarith
    · have : (k.val : ℚ) + 2 ≤ j.val := by exact_mod_cast (show k.val + 2 ≤ j.val by omega)
      simp only [if_neg h1]; norm_num; constructor <;> linarith
  unfold Matrix.permanent; simp only [Matrix.transpose_apply]
  have hprod (σ : Perm (Fin (n + 1))) : ∏ i, M i (σ i) = w σ + if σ 0 = Fin.last n then w σ else 0 := by
    simp only [hM]; rw [prod_mul_distrib, Fin.prod_univ_succ fun i => if i = 0 ∧ σ i = Fin.last n then (2 : ℤ) else 1]
    simp only [Fin.succ_ne_zero, false_and, if_false, prod_const_one, mul_one, true_and]; unfold w; split_ifs <;> ring
  rw [sum_congr rfl fun σ _ => hprod σ, sum_add_distrib, Weq, Veq]
