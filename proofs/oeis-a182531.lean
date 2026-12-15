import OMAStatements.S_oeis_a182531
import Mathlib

-- Problem: A182531: Extremal graph numbers for a triangle with an edge off it.
-- Upstream: formal-conjectures statements/oeis-a182531.lean:0 (declaration OMA.S_oeis_a182531.main)
-- First Lean proof: npnelson (#34778). Subsequent proof: usjpin (#53015).
-- In a paw-free graph every triangle is isolated. Hence for n ≥ 4 each edge
-- has endpoint degree sum at most n. Partitioning the vertices into the
-- neighbors and non-neighbors of a maximum-degree vertex yields Mantel's bound.

open SimpleGraph Finset OMA.S_oeis_a182531 in
theorem OMA.solution : type_of% @OMA.S_oeis_a182531.main := by
  intro n _
  refine le_antisymm ?_ ?_
  · rw [← Fintype.card_fin n, extremalNumber_le_iff]
    intro G _ hG
    by_cases hn : 4 ≤ n
    · have htri : ∀ {a b c : Fin n}, G.Adj a b → G.Adj a c → G.Adj b c → G.degree a ≤ 2 := fun {a b c} hab hac hbc => by
        have hsub : G.neighborFinset a ⊆ {b, c} := fun d hd => by
          by_contra hout; simp only [mem_insert, mem_singleton, not_or] at hout
          have had := (G.mem_neighborFinset a d).mp hd
          have := hab.ne; have := hac.ne; have := hbc.ne; have := had.ne
          exact hG (isContained_iff_exists_le_comap.mpr ⟨⟨![a, b, c, d], fun i j h => by
            fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩,
            fun i j h => show G.Adj (![a, b, c, d] i) (![a, b, c, d] j) from by
              fin_cases i <;> fin_cases j <;> simp_all [paw, G.adj_comm]⟩)
        exact (card_le_card hsub).trans card_le_two
      let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
      let S := G.neighborFinset v
      have size : #S + #Sᶜ = n := by rw [S.card_add_card_compl, Fintype.card_fin]
      have near := S.sum_le_card_nsmul (fun w => G.degree w) (#Sᶜ) fun w hw => by
        have hvw := (G.mem_neighborFinset v w).mp hw
        have hbd : #S + G.degree w ≤ n := by
          by_cases h : Disjoint (G.neighborFinset v) (G.neighborFinset w)
          · rw [← G.card_neighborFinset_eq_degree, ← card_union_of_disjoint h]
            simpa using card_le_univ (S ∪ G.neighborFinset w)
          · obtain ⟨c, ha, hb⟩ := not_disjoint_iff.mp h
            have := htri hvw ((G.mem_neighborFinset v c).mp ha) ((G.mem_neighborFinset w c).mp hb)
            have := htri hvw.symm ((G.mem_neighborFinset w c).mp hb) ((G.mem_neighborFinset v c).mp ha)
            change G.degree v + G.degree w ≤ n; omega
        omega
      have far := Sᶜ.sum_le_card_nsmul (fun w => G.degree w) (#S) fun w _ => (G.degree_le_maxDegree w).trans_eq hv
      have total := add_le_add near far
      rw [sum_add_sum_compl, G.sum_degrees_eq_twice_card_edges] at total
      simp only [nsmul_eq_mul] at total
      have prod := four_mul_le_sq_add (#S) (#Sᶜ); rw [size] at prod
      simp only [Fintype.card_fin, if_neg (show n ≠ 3 by omega)]
      rw [Nat.le_div_iff_mul_le (by decide)]; nlinarith
    · have h := G.card_edgeFinset_le_card_choose_two
      simp only [Fintype.card_fin] at h ⊢
      interval_cases n <;> simpa [Nat.choose] using h
  · split_ifs with h3
    · subst h3
      have hfree : paw.Free (⊤ : SimpleGraph (Fin 3)) := fun ⟨f⟩ => by
        have := Fintype.card_le_of_injective f f.injective; simp at this
      have h := card_edgeFinset_le_extremalNumber hfree
      rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at h; exact h
    · have hK3 : (⊤ : SimpleGraph (Fin 3)) ⊑ paw :=
        isContained_iff_exists_le_comap.mpr ⟨Fin.castSuccEmb, fun i j hij =>
          ⟨Fin.castSuccEmb.injective.ne hij, Or.inl ⟨i.isLt, j.isLt⟩⟩⟩
      have h := hK3.extremalNumber_le (n := n)
      rw [extremalNumber_top, card_edgeFinset_turanGraph, show Fintype.card (Fin 3) - 1 = 2 by simp] at h
      refine le_trans (le_of_eq ?_) h
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · simp
      · have h1 : (2 * k + 1) % 2 = 1 := by omega
        have h2 : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
        rw [h1, h2]; simp; omega
