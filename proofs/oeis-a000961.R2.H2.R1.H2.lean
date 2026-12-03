import OMAReductions.R_oeis_a000961_R2_H2_R1

-- Step oeis-a000961.R2.H2.R1.H2: hypothesis H2 of reduction oeis-a000961.R2.H2.R1
-- Credit: @pankovpv

private lemma prod_le_prod_sub_one_add_erase_sum (T : Finset ℕ) (hT : ∀ r ∈ T, 1 ≤ r) :
    (∏ r ∈ T, (r : ℤ)) ≤
      (∏ r ∈ T, ((r : ℤ) - 1)) + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hs : ∀ r ∈ s, 1 ≤ r := fun r hr => hT r (Finset.mem_insert_of_mem hr)
    have hx1 : (1 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hT x (Finset.mem_insert_self x s)
    have hih := ih hs
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx,
      Finset.erase_insert hx]
    have hsum : ∑ r ∈ s, ∏ q ∈ (insert x s).erase r, (q : ℤ) =
        (x : ℤ) * ∑ r ∈ s, ∏ q ∈ s.erase r, (q : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hne : r ≠ x := fun h => hx (h ▸ hr)
      rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [hx])]
    rw [hsum]
    have hS_nonneg : (0 : ℤ) ≤ ∑ r ∈ s, ∏ q ∈ s.erase r, (q : ℤ) :=
      Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
    have hmul : ((x : ℤ) - 1) * (∏ r ∈ s, (r : ℤ)) ≤
        ((x : ℤ) - 1) * ((∏ r ∈ s, ((r : ℤ) - 1)) + ∑ r ∈ s, ∏ q ∈ s.erase r, (q : ℤ)) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    linarith

theorem OMA.solution : OMA.R_oeis_a000961_R2_H2_R1.H2 := by
  intro T _ hall
  exact prod_le_prod_sub_one_add_erase_sum T fun r hr => (hall r hr).1.one_le
