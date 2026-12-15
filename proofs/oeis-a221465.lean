import OMAStatements.S_oeis_a221465
import Mathlib

open PowerSeries OMA.S_oeis_a221465

theorem OMA.solution : type_of% @OMA.S_oeis_a221465.main := by
  have ha n : a n = n ^ 5 + 3 * n ^ 4 + n ^ 3 := by
    let e : (Fin 6 → Fin (n + 1)) ≃
        Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) :=
      ⟨fun x => (x 0, x 1, x 2, x 3, x 4, x 5),
        fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2],
        fun x => funext fun i => by fin_cases i <;> rfl, fun _ => rfl⟩
    have hpred (x : Fin 6 → Fin (n + 1)) :
        (∀ i : Fin 6, ∃ j : Fin 6, (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) ∧ x i ≠ x j) ↔
          x 1 ≠ x 0 ∧ ¬ (x 1 = x 2 ∧ x 2 = x 3) ∧ ¬ (x 2 = x 3 ∧ x 3 = x 4) ∧ x 5 ≠ x 4 := by
      simp only [Fin.forall_fin_succ, Fin.exists_fin_succ, IsEmpty.forall_iff]; simp
      refine ⟨fun ⟨h0, _, h2, h3, _, h5⟩ =>
        ⟨fun h => h0 h.symm, fun h h' => h2.elim (· h.symm) (· h'), fun h h' => h3.elim (· h.symm) (· h'), h5⟩,
        fun ⟨h1, h2, h3, h5⟩ => ⟨fun h => h1 h.symm, Or.inl h1,
          if h : x 2 = x 1 then Or.inr (h2 h.symm) else Or.inl h,
          if h : x 3 = x 2 then Or.inr (h3 h.symm) else Or.inl h, Or.inr fun h' => h5 h'.symm, h5⟩⟩
    have hlast (P : Prop) [Decidable P] (d : Fin (n + 1)) :
        (Finset.univ.filter fun e : Fin (n + 1) => P ∧ ¬ e = d).card = if P then n else 0 := by
      by_cases hP : P <;> simp [hP, Finset.filter_ne']
    have hse (c d : Fin (n + 1)) :
        (∑ e : Fin (n + 1), if ¬ (c = d ∧ d = e) then n else 0) = if c = d then n * n else (n + 1) * n := by
      by_cases h : c = d
      · subst h; simp [Finset.sum_ite, Finset.filter_ne]
      · simp [h]
    have hsd (b c : Fin (n + 1)) :
        (∑ d : Fin (n + 1), if ¬ (b = c ∧ c = d) then (if c = d then n * n else (n + 1) * n) else 0) =
          if b = c then n * ((n + 1) * n) else n * n + n * ((n + 1) * n) := by
      by_cases h : b = c
      · subst h; simp [Finset.sum_ite, Finset.filter_ne]; exact Or.inl fun x hx h => hx h.symm
      · simp [h]; rw [Finset.sum_ite]; simp [Finset.filter_eq, Finset.filter_ne]
    have hsc (b : Fin (n + 1)) :
        (∑ c : Fin (n + 1), if b = c then n * ((n + 1) * n) else n * n + n * ((n + 1) * n)) =
          n * ((n + 1) * n) + n * (n * n + n * ((n + 1) * n)) := by
      rw [Finset.sum_ite]; simp [Finset.filter_eq, Finset.filter_ne]
    have hso (K : ℕ) : (∑ b : Fin (n + 1), if b ≠ 0 then K else 0) = n * K := by
      rw [Finset.sum_ite]; simp [Finset.filter_ne']
    have he p : e.symm p = ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2] := rfl
    rw [a, Finset.card_filter, ← e.symm.sum_comp]
    simp only [hpred, he, Fintype.sum_prod_type]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← and_assoc, Finset.sum_boole, Nat.cast_id]
    simp only [hlast]
    simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [hse, hsd, hsc, hso]
    ring
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    simp only [ha, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
      show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega,
      show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
    push_cast; ring
  · rw [show (1 - X : PowerSeries ℤ) ^ 6 = 1 - C 6 * X ^ 1 + C 15 * X ^ 2 - C 20 * X ^ 3 +
        C 15 * X ^ 4 - C 6 * X ^ 5 + X ^ 6 by simp only [map_ofNat]; ring,
      show (X * (5 + 58 * X + 60 * X ^ 2 - 2 * X ^ 3 - X ^ 4) : PowerSeries ℤ) =
        C 5 * X ^ 1 + C 58 * X ^ 2 + C 60 * X ^ 3 - C 2 * X ^ 4 - X ^ 5 by simp only [map_ofNat]; ring]
    ext k
    simp only [sub_mul, add_mul, mul_assoc, one_mul, map_sub, map_add,
      coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_mk, ha]
    by_cases hk : k < 6
    · interval_cases k <;> norm_num
    · simp (disch := omega) only [if_pos, if_neg]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 6 := ⟨k - 6, by omega⟩
      simp only [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
        show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega,
        show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      push_cast; ring
