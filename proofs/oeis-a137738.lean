import OMAStatements.S_oeis_a137738

open OMA.S_oeis_a137738 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a137738.main) := by
  classical
  intro conj
  have uc (n : ℕ) : T 1 (n + 1) = 1 := by
    have ur : ∀ n, Reach 1 (List.replicate (n + 1) 0) := fun n => by
      induction n with
      | zero => exact .refl
      | succ n ih => exact ih.tail ⟨[], [0], List.replicate n 0, rfl, rfl⟩
    refine Finset.card_eq_one.2 ⟨fun _ => 0, by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _, fun h => by rw [h, List.ofFn_const]; exact ur n⟩⟩
  have tw : 1 < T 5 8 := Finset.one_lt_card.2 ⟨![0, 0, 0, 0, 1, 2, 3, 4],
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (Relation.ReflTransGen.single ⟨[], [0], [1, 2, 3, 4], rfl, rfl⟩).tail
      ⟨[], [0, 0], [1, 2, 3, 4], rfl, rfl⟩⟩,
    ![0, 1, 2, 3, 4, 4, 4, 4],
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (Relation.ReflTransGen.single ⟨[0, 1, 2, 3], [4], [], rfl, rfl⟩).tail
      ⟨[0, 1, 2, 3], [4, 4], [], rfl, rfl⟩⟩,
    fun h => (by decide : (0 : Fin 5) ≠ 1) (congrFun h (1 : Fin 8))⟩
  obtain ⟨Q, hM, hD, hQ⟩ := conj 1 le_rfl
  have h3 := hQ 3 (by decide); have h4 := hQ 4 (by decide)
  change (1 : ℤ) * T 1 7 = 1 * (∑ k ∈ Finset.Icc 2 4, (T k (k + 3) : ℤ)) - Q.eval 3 at h3
  change (1 : ℤ) * T 1 8 = 1 * (∑ k ∈ Finset.Icc 2 5, (T k (k + 3) : ℤ)) - Q.eval 4 at h4
  simp only [one_mul, uc 6, uc 7, Nat.cast_one] at h3 h4
  rw [Finset.sum_Icc_succ_top (by decide : 2 ≤ 4 + 1)] at h4
  norm_num only [Nat.reduceAdd] at h4
  have hE : Q.eval 4 - Q.eval 3 ≤ 1 := by
    by_cases h : Q.natDegree = 1
    · rw [hM.eq_X_add_C h]; simp
    · rw [Polynomial.eq_C_of_natDegree_eq_zero (show Q.natDegree = 0 by omega)]; simp
  have : 1 < (T 5 8 : ℤ) := by exact_mod_cast tw
  omega
