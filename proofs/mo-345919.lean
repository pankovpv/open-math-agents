import OMAStatements.S_mo_345919
import Mathlib

open Submodule Algebra in
theorem OMA.solution : type_of% @OMA.S_mo_345919.main := by
  intro k A _ _ _ L x y hmono h1 hfin hmul hval hx2 hx1 hy3 hy2
  let S := adjoin k ({x, y} : Set A)
  have hfd : ∀ n, 1 ≤ n → FiniteDimensional k (L n) := fun n hn =>
    Module.finite_of_finrank_pos (by rw [hfin n hn]; omega)
  have hz : ∀ n, 2 ≤ n → ∃ z ∈ S, z ∈ L n ∧ z ∉ L (n - 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      have hxa : x ∈ S := subset_adjoin (by simp)
      rcases show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega with rfl | rfl | hn4
      · exact ⟨x, hxa, hx2, hx1⟩
      · exact ⟨y, subset_adjoin (by simp), hy3, hy2⟩
      · obtain ⟨z, hzS, hzm, hzm1⟩ := ih (n - 2) (by omega) (by omega)
        refine ⟨z * x, S.mul_mem hzS hxa, ?_, ?_⟩
        · simpa [show n - 2 + 2 = n by omega] using hmul _ _ _ _ hzm hx2
        · simpa [show n - 2 + 2 - 1 = n - 1 by omega] using
            hval _ _ _ _ (by omega) le_rfl hzm hzm1 hx2 hx1
  have hle : ∀ n, L n ≤ S.toSubmodule := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.lt_or_ge n 2 with hn | hn
      · have := hfd 1 le_rfl
        have hL1 : L 1 = span k {(1 : A)} := (eq_of_le_of_finrank_eq (span_le.2 (by simpa))
          (by rw [hfin 1 le_rfl, finrank_span_singleton]; exact fun h0 =>
            hx1 (by rw [← mul_one x, h0, mul_zero]; exact zero_mem _))).symm
        exact (hmono (by omega)).trans (hL1.le.trans (span_le.2 (by simp [S.one_mem])))
      · obtain ⟨z, hzS, hzn, hzn1⟩ := hz n hn
        have := hfd n (by omega)
        have := hfd (n - 1) (by omega)
        have hle' : L (n - 1) ⊔ span k {z} ≤ L n := sup_le (hmono (by omega)) (span_le.2 (by simpa))
        have := finiteDimensional_of_le hle'
        have hlt : L (n - 1) < L (n - 1) ⊔ span k {z} := lt_of_le_of_ne le_sup_left fun h =>
          hzn1 (h ▸ mem_sup_right (mem_span_singleton_self z))
        have hlt := finrank_lt_finrank_of_lt hlt
        rw [hfin (n - 1) (by omega)] at hlt
        rw [← eq_of_le_of_finrank_le hle' (by rw [hfin n (by omega)]; omega)]
        exact sup_le (ih _ (by omega)) (span_le.2 (by simpa))
  refine le_antisymm (iSup_le hle) fun w hw => ?_
  induction hw using adjoin_induction with
  | mem a ha =>
    rcases ha with rfl | rfl
    · exact mem_iSup_of_mem 2 hx2
    · exact mem_iSup_of_mem 3 hy3
  | algebraMap r =>
    exact mem_iSup_of_mem 1 (by rw [algebraMap_eq_smul_one]; exact smul_mem _ r h1)
  | add _ _ _ _ ha hb => exact add_mem ha hb
  | mul _ _ _ _ ha hb =>
    rw [mem_iSup_of_directed L hmono.directed_le] at ha hb ⊢
    obtain ⟨m, hm⟩ := ha; obtain ⟨n, hn⟩ := hb
    exact ⟨m + n, hmul _ _ _ _ hm hn⟩
