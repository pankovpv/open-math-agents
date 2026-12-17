import OMAStatements.S_oeis_a208428
import Mathlib.Tactic

open OMA.S_oeis_a208428 PowerSeries

private def ready (b : Boundary) : Bool := b.seenOne && b.previous.isSome

set_option maxRecDepth 8192 in
private lemma first : (boundaries 2).all ready = true := by decide +kernel

private lemma four : ∀ old cur : Row, (extend ⟨some old, cur, true⟩).length = 4 := by decide +kernel

set_option maxRecDepth 8192 in
private lemma initial : a 0 = 0 ∧ a 1 = 2 ∧ a 2 = 14 ∧ a 3 = 54 := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a208428.main := by
  have allReady (n : ℕ) : ∀ b ∈ boundaries (n + 2), ready b = true := by
    induction n with
    | zero => exact List.all_eq_true.1 first
    | succ n ih =>
      intro b hb
      obtain ⟨old, h1, h2⟩ := List.mem_flatMap.1 hb
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 h2
      simp [ready, (Bool.and_eq_true_iff.1 (ih old h1)).1]
  have countNext (bs : List Boundary) (h : ∀ b ∈ bs, ready b = true) : (bs.flatMap extend).length = 4 * bs.length := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      have hd : (extend b).length = 4 := by
        have hb := h b (by simp)
        rcases b with ⟨_ | r, cur, _ | _⟩ <;> first | exact four r cur | simp [ready] at hb
      simp only [List.flatMap_cons, List.length_append, List.length_cons, hd, ih fun v hv => h v (.tail _ hv)]; omega
  have hr (n : ℕ) : a (n + 4) = 4 * a (n + 3) := countNext _ (allReady n)
  refine ⟨hr, ?_, fun n => ?_⟩
  · let F := PowerSeries.mk fun n => (a n : ℚ)
    have h : F - C (4 : ℚ) * (F * X) = C (2 : ℚ) * X + C (6 : ℚ) * X ^ 2 - C (2 : ℚ) * X ^ 3 := by
      ext k
      rcases k with _ | _ | _ | _ | j
      · norm_num [F, initial.1]
      · norm_num [F, coeff_C_mul, coeff_succ_mul_X, coeff_X, coeff_X_pow, initial.1, initial.2.1]
      · norm_num [F, coeff_C_mul, coeff_succ_mul_X, coeff_X, coeff_X_pow, initial.2.1, initial.2.2.1]
      · norm_num [F, coeff_C_mul, coeff_succ_mul_X, coeff_X, coeff_X_pow, initial.2.2.1, initial.2.2.2]
      · have hq : (a (j + 4) : ℚ) = 4 * a (j + 3) := by exact_mod_cast hr j
        simp [F, coeff_C_mul, coeff_succ_mul_X, coeff_X_pow, hq]
    change (1 - 4 * X) * F = _
    simp only [map_ofNat] at h
    linear_combination h
  · induction n with
    | zero => exact initial.2.2.2
    | succ n ih => rw [hr n, ih, show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by omega, pow_add]; ring
