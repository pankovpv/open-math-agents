import OMAStatements.S_oeis_a233106

/-!
Count suffixes in three stages, according to whether the letters 1 and 2 have appeared.
Once both have appeared there are five continuations at every step. After the first 1,
three choices stay in that stage and the letter 2 advances to the final stage. Before
the first 1 the only possible letters are 0 and 1, respectively staying and advancing.
-/

open OMA.S_oeis_a233106 PowerSeries

private def c (n : ℕ) (q : List (Fin 6) → Bool) : ℚ :=
  ∑ x : Fin n → Fin 6, if q (List.ofFn x) then 1 else 0

private lemma cs (n : ℕ) (q : List (Fin 6) → Bool) :
    c (n + 1) q = ∑ x : Fin 6, c n (fun l => q (x :: l)) := by
  unfold c
  rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_cons]

private lemma cst (n : ℕ) (p : Fin 6) (s t : Bool) :
    c (n + 1) (ok p s t) =
      ∑ x : Fin 6, if (x.val + p.val ≠ 5 ∧ (s = true ∨ ¬ (x.val = 2 ∨ x.val = 3 ∨ x.val = 4)) ∧
        (t = true ∨ x.val ≠ 3)) then
        c n (ok x (s || decide (x.val = 1)) (t || decide (x.val = 2))) else 0 := by
  rw [cs]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x.val + p.val = 5 <;> cases s <;> cases t <;>
    simp [ok, h, Bool.and_assoc, c, apply_ite] <;> split_ifs <;> simp_all

theorem OMA.solution : type_of% @OMA.S_oeis_a233106.main := by
  have cnt : ∀ n, (∀ p : Fin 6, c n (ok p true true) = 5 ^ n) ∧
      (∀ p : Fin 6, p ≠ 2 → p ≠ 3 → c n (ok p true false) = (5 ^ n + 3 ^ n) / 2) ∧
      c n (ok 0 false false) = (5 ^ n + 2 * 3 ^ n + 5) / 8 := fun n => by
    induction n with
    | zero => norm_num [c, ok]
    | succ n ih =>
      rcases ih with ⟨b, o, z⟩
      have o1 := o 1 (by decide) (by decide)
      refine ⟨fun p => ?_, fun p h2 h3 => ?_, ?_⟩
      · rw [cst]; fin_cases p <;> norm_num [Fin.sum_univ_succ, b, pow_succ] <;> ring
      · rw [cst]
        fin_cases p <;> first
          | exact (h2 rfl).elim
          | exact (h3 rfl).elim
          | norm_num [Fin.sum_univ_succ, b, pow_succ]
            simp (disch := decide) only [o]
            ring
      · rw [cst]; norm_num [Fin.sum_univ_succ, z, o1, pow_succ]; ring
  have h : ∀ n, 1 ≤ n → (a n : ℚ) = (75 + 10 * 3 ^ n + 3 * 5 ^ n) / 120 := fun n hn => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have ha : (a (j + 1) : ℚ) = c (j + 1) valid := by simp [a, c, Finset.sum_boole]
    have cf : c j (fun _ => false) = 0 := by simp [c]
    rw [ha, cs]
    norm_num [Fin.sum_univ_succ, valid, cf, (cnt j).2.2, pow_succ]; ring
  refine ⟨?_, h⟩
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  rw [show gf * ((1 - X) * (1 - 3 * X) * (1 - 5 * X)) =
      gf - C 9 * (gf * X ^ 1) + C 23 * (gf * X ^ 2) - C 15 * (gf * X ^ 3) by
      simp only [map_ofNat]; ring,
    show (X : ℚ⟦X⟧) * (1 - 7 * X + 11 * X ^ 2) = X ^ 1 - C 7 * X ^ 2 + C 11 * X ^ 3 by
      simp only [map_ofNat]; ring]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, gf, coeff_mk]
  rcases n with _ | _ | _ | _ | k
  · norm_num
  · norm_num [h]
  · norm_num [h]
  · norm_num [h]
  · simp (disch := omega) only [coeff_C, if_pos, if_neg, zero_mul, mul_zero, add_zero, sub_zero, h,
      show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
      show k + 4 - 3 = k + 1 by omega]
    simp only [pow_succ]; ring
