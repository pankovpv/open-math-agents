import OMAStatements.S_mo_460281

open Set OMA.S_mo_460281
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460281.main) := by
  intro H
  let u : Space 2 → ℝ := fun z => z 0 * z 1
  let C : Set (Space 2) := Icc ![-1, 0] ![1, 0]
  let D : Set (Space 2) := Icc ![0, -1] ![0, 1]
  have g0 (z : Space 2) : grad u z 0 = z 1 := by
    simpa [grad, u, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      using ((hasDerivAt_id (z 0)).mul_const (z 1)).deriv
  have g1 (z : Space 2) : grad u z 1 = z 0 := by
    simpa [grad, u, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      using ((hasDerivAt_id (z 1)).const_mul (z 0)).deriv
  have gn (z : Space 2) i : grad (fun x => -u x) z i = -grad u z i := by simp [grad]
  have hC z : z ∈ C ↔ -1 ≤ z 0 ∧ z 0 ≤ 1 ∧ z 1 = 0 := by
    simp only [C, mem_Icc, Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, c, le_antisymm d b⟩, fun ⟨a, b, c⟩ => by simp [a, b, c]⟩
  have hD z : z ∈ D ↔ z 0 = 0 ∧ -1 ≤ z 1 ∧ z 1 ≤ 1 := by
    simp only [D, mem_Icc, Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨le_antisymm c a, b, d⟩, fun ⟨a, b, c⟩ => by simp [a, b, c]⟩
  have hc : Convex ℝ C := convex_Icc _ _
  have hu0 x (hx : x ∈ C) : u x = 0 := by simp [u, ((hC x).1 hx).2.2]
  have hu : ConvexOn ℝ C u := ⟨hc, fun x hx y hy _ _ ha hb hab => by
    simp [hu0 x hx, hu0 y hy, hu0 _ (hc hx hy ha hb hab)]⟩
  have hv : ConvexOn ℝ C (fun x => -u x) := ⟨hc, fun x hx y hy _ _ ha hb hab => by
    simp [hu0 x hx, hu0 y hy, hu0 _ (hc hx hy ha hb hab)]⟩
  have hs : ContDiff ℝ ∞ u := (contDiff_apply ℝ ℝ 0).mul (contDiff_apply ℝ ℝ 1)
  have him : grad u '' C = D := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨h0, h1, h2⟩ := (hC x).1 hx
      exact (hD _).2 ⟨by simp [g0, h2], by simp [g1, h0], by simp [g1, h1]⟩
    · intro hz
      obtain ⟨h0, h1, h2⟩ := (hD z).1 hz
      exact ⟨![z 1, 0], (hC _).2 (by simp [h1, h2]), funext (Fin.forall_fin_two.2 (by simp [g0, g1, h0]))⟩
  have hvm : grad (fun x => -u x) '' C = D := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨h0, h1, h2⟩ := (hC x).1 hx
      exact (hD _).2 ⟨by simp [gn, g0, h2], by simp [gn, g1]; linarith, by simp [gn, g1]; linarith⟩
    · intro hz
      obtain ⟨h0, h1, h2⟩ := (hD z).1 hz
      exact ⟨![-z 1, 0], (hC _).2 ⟨by simp; linarith, by simp; linarith, rfl⟩,
        funext (Fin.forall_fin_two.2 (by simp [gn, g0, g1, h0]))⟩
  have heq := H 2 C D u (fun x => -u x) isCompact_Icc hc hs hs.neg hu hv him hvm (convex_Icc _ _)
    (1 / 2) (by norm_num)
  have hp : (![0, 1] : Space 2) ∈ D := (hD _).2 (by norm_num)
  rw [← heq] at hp
  obtain ⟨x, _, hx⟩ := hp
  have h := congrFun hx 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gn, g1, Matrix.cons_val_one, Matrix.cons_val_zero] at h
  linarith
