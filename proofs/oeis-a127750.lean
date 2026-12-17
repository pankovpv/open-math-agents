import OMAStatements.S_oeis_a127750

-- Credit: @oh-meh
open OMA.S_oeis_a127750 Matrix Finset

private def sb : ℕ → ℤ
  | 0 => 0
  | n + 1 => 2 * n + 1 + sb ((n + 1) / 2)

private def u (n : ℕ) : ℤ := sb (n + 1) - sb n

theorem OMA.solution : type_of% @OMA.S_oeis_a127750.main := fun N i => by
  have sbs : ∀ n, sb (n + 1) = 2 * n + 1 + sb ((n + 1) / 2) := fun _ => by rw [sb]
  refine ⟨u i.val, ?_, ?_⟩
  · classical
    let A := triangle N
    let v : Fin N → ℚ := fun k => u k.val
    have hsum : ∀ m, ∑ j ∈ range m, (u j : ℚ) = sb m := fun m => by
      induction m with
      | zero => simp [sb]
      | succ m ih => rw [sum_range_succ, ih, u, Int.cast_sub]; ring
    have hd : A.IsLowerTriangular := fun j k h => by simp [A, triangle, not_le_of_gt (show j.val < k.val from h)]
    have hu : IsUnit A.det := by
      rw [A.det_of_isLowerTriangular hd, isUnit_iff_ne_zero]
      exact prod_ne_zero_iff.mpr fun j _ => by simp [A, triangle, show j.val ≤ 2 * j.val by omega]; positivity
    have hv : A *ᵥ v = fun _ => 1 := by
      funext j
      change (∑ k : Fin N, (if k.val ≤ j.val ∧ j.val ≤ 2 * k.val then (1 : ℚ) / (2 * j.val + 1) else 0) * u k.val) = 1
      simp only [ite_mul, zero_mul]
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => if k ≤ j.val ∧ j.val ≤ 2 * k then (1 : ℚ) / (2 * j.val + 1) * u k else 0),
        ← sum_filter, show (range N).filter (fun k => k ≤ j.val ∧ j.val ≤ 2 * k) = Ico ((j.val + 1) / 2) (j.val + 1) by
          ext k; simp only [mem_filter, mem_range, mem_Ico]; have := j.isLt; omega,
        ← mul_sum, sum_Ico_eq_sub _ (by omega), hsum, hsum, sbs]
      push_cast; field_simp; ring
    have hi := congrArg (A⁻¹ *ᵥ ·) hv
    rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec] at hi
    simpa [a, A, v, mulVec, dotProduct] using (congrFun hi i).symm
  · generalize i.val = n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases eq_or_ne n 0 with rfl | hn
      · simp [u, sb, A036987, show ∃ m : ℕ, 0 = 2 ^ m - 1 from ⟨0, rfl⟩]
      rcases Nat.even_or_odd n with ⟨x, hx⟩ | ⟨x, hx⟩
      · have hx' : n = 2 * x := by omega
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
        have ha : ¬ ∃ m : ℕ, n = 2 ^ m - 1 := by
          rintro ⟨_ | m, hm⟩
          · norm_num at hm; omega
          · rw [pow_succ] at hm; have := Nat.two_pow_pos m; omega
        have he : u (2 * (j + 1)) = 2 := by
          unfold u; rw [sbs, show 2 * (j + 1) = 2 * j + 1 + 1 by omega, sbs (2 * j + 1),
            show (2 * j + 1 + 1 + 1) / 2 = j + 1 by omega, show (2 * j + 1 + 1) / 2 = j + 1 by omega]
          push_cast; ring
        rw [A036987, if_neg ha, hx', he]; decide
      · have hx' : n = 2 * x + 1 := by omega
        have eqv : (∃ m : ℕ, n = 2 ^ m - 1) ↔ (∃ m : ℕ, x = 2 ^ m - 1) :=
          ⟨fun ⟨m, hm⟩ => match m with
            | 0 => by norm_num at hm; omega
            | m + 1 => ⟨m, by rw [pow_succ] at hm; have := Nat.two_pow_pos m; omega⟩,
           fun ⟨m, hm⟩ => ⟨m + 1, by rw [pow_succ]; have := Nat.two_pow_pos m; omega⟩⟩
        have ho : u (2 * x + 1) = 2 + u x := by
          unfold u; rw [sbs (2 * x + 1), sbs (2 * x),
            show (2 * x + 1 + 1) / 2 = x + 1 by omega, show (2 * x + 1) / 2 = x by omega]
          push_cast; ring
        have := ih x (by omega)
        have ha : A036987 n = A036987 x := by by_cases yes : ∃ m, x = 2 ^ m - 1 <;> simp [A036987, yes, eqv]
        rw [ha, ← this, hx', ho]; omega
