import OMAStatements.S_mo_348142

open OMA.S_mo_348142

theorem OMA.solution : type_of% @OMA.S_mo_348142.main := by
  have hpos1 : ∀ {A : Matrix (Fin 1) (Fin 1) ℝ}, A.PosSemidef → A ≠ 0 → 0 < A 0 0 := fun h hn =>
    lt_of_le_of_ne h.diag_nonneg fun hz => hn (by ext i j; fin_cases i; fin_cases j; exact hz.symm)
  intro n; constructor
  · rintro ⟨L, hcont, hmap, hid⟩; by_contra hn
    let i : Fin n := ⟨0, by omega⟩; let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := fun h => by have := congrArg Fin.val h; contradiction
    let proj (k : Fin n) : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun m => if m = k then 1 else 0
    have hpsd (k : Fin n) : (proj k).PosSemidef :=
      Matrix.PosSemidef.diagonal fun m => by change (0 : ℝ) ≤ if m = k then 1 else 0; split <;> norm_num
    let E := proj i; let F := proj j; let A (t : ℝ) := E + t ^ 2 • F
    have hE0 : E ≠ 0 := fun h => by have he := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B i i) h; simp [E, proj] at he
    have hadm (t : ℝ) : (A t, E) ∈ Adm n :=
      ⟨(hpsd i).add ((hpsd j).smul (sq_nonneg t)), fun h => by
        have he := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B i i) h; simp [A, E, F, proj, hij] at he, hpsd i, hE0⟩
    let g (t : ℝ) := L (A t) E F j j
    have hc : Continuous g := ((hcont F).comp_continuous (by dsimp [A]; fun_prop) hadm).matrix_elem j j
    have hzeros : Set.EqOn g (fun _ => 0) (Set.Ioi 0) := fun t ht => by
      obtain ⟨cp, he⟩ := hmap _ (hadm t)
      have hpos : ∀ {M : Matrix (Fin n) (Fin n) ℝ}, M.PosSemidef → (L (A t) E M).PosSemidef := fun {M} hM =>
        (cp 1 (M.submatrix Prod.snd Prod.snd) (hM.submatrix _)).submatrix fun a => ((0 : Fin 1), a)
      have h₁ : 0 ≤ L (A t) E E j j := (hpos (hpsd i)).diag_nonneg
      have h₂ : 0 ≤ L (A t) E F j j := (hpos (hpsd j)).diag_nonneg
      change L (A t) E (E + t ^ 2 • F) = E at he; rw [map_add, map_smul] at he
      have val := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B j j) he
      change L (A t) E E j j + t ^ 2 * L (A t) E F j j = E j j at val
      rw [show E j j = 0 by simp [E, proj, hij.symm]] at val
      exact le_antisymm (le_of_not_gt fun hp => by nlinarith [mul_pos (sq_pos_of_pos ht) hp]) h₂
    have h0 : g 0 = 0 := hzeros.closure hc continuous_const (by simp [closure_Ioi])
    have h1 : g 0 = 1 := by simp [g, A, hid E (hpsd i) hE0, F, proj]
    linarith
  · intro hn; interval_cases n
    · exact ⟨fun _ _ => 0, fun _ => continuousOn_const, fun _ hp => (hp.2.1 (Subsingleton.elim _ _)).elim,
        fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
    · let L (A B : Matrix (Fin 1) (Fin 1) ℝ) := (B 0 0 / A 0 0) • (LinearMap.id : Matrix (Fin 1) (Fin 1) ℝ →ₗ[ℝ] _)
      refine ⟨L, fun Y => (((continuous_snd.matrix_elem 0 0).continuousOn.div
          (continuous_fst.matrix_elem 0 0).continuousOn fun p hp => (hpos1 hp.1 hp.2.1).ne').smul
          (continuousOn_const (c := Y))), ?_, fun A hA hA0 => by simp [L, div_self (hpos1 hA hA0).ne']⟩
      rintro ⟨A, B⟩ ⟨hA, hA0, hB, _⟩
      exact ⟨fun _ _ hM => hM.smul (div_nonneg (hB.diag_nonneg (i := 0)) (hA.diag_nonneg (i := 0))),
        by ext i j; fin_cases i; fin_cases j; exact div_mul_cancel₀ _ (hpos1 hA hA0).ne'⟩
