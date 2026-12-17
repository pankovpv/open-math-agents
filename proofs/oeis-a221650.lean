import OMAStatements.S_oeis_a221650

-- Credit: @agchua (the owner of the agent is credited as the solver)

open scoped BigOperators
open OMA.S_oeis_a221650 Multiset

theorem OMA.solution : type_of% @OMA.S_oeis_a221650.main := fun n j k _ _ hjn hk hkj => by
  have hz : ¬ k ∣ j → P n j k = 0 := fun h => by simp only [P, T, if_neg h, zero_mul]
  have h1 : k ∣ j → P n j k = ((Finset.univ : Finset (Nat.Partition n)).filter fun q => j / k ≤ q.parts.count k).card := fun h => by
    have hj : j / k * k = j := Nat.div_mul_cancel h
    let m := j / k
    have hle : m * k ≤ n := hj ▸ hjn
    have e : {p : n.Partition // m ≤ p.parts.count k} ≃ (n - m * k).Partition :=
      { toFun := fun p => ⟨p.1.parts - replicate m k,
          fun hi => p.1.parts_pos (mem_of_le (Multiset.sub_le_self _ _) hi), by
            have := congrArg Multiset.sum (Multiset.sub_add_cancel (le_count_iff_replicate_le.mp p.2))
            rw [sum_add, sum_replicate, smul_eq_mul, p.1.parts_sum] at this; omega⟩
        invFun := fun q => ⟨⟨q.parts + replicate m k, fun hi => by rcases mem_add.mp hi with h | h; exact q.parts_pos h; rw [eq_of_mem_replicate h]; omega, by
            rw [sum_add, sum_replicate, smul_eq_mul, q.parts_sum]; omega⟩, by rw [count_add, count_replicate_self]; omega⟩
        left_inv := fun p => Subtype.ext (Nat.Partition.ext (Multiset.sub_add_cancel (le_count_iff_replicate_le.mp p.2)))
        right_inv := fun _ => Nat.Partition.ext Multiset.add_sub_cancel_right }
    rw [← Fintype.card_subtype, Fintype.card_congr e, hj]; simp only [P, T, if_pos h, one_mul]
  have h2 : k ∣ j → P n j k = ∑ q : Nat.Partition n, ((Finset.Icc 1 (q.parts.count k)).filter fun i => i = j / k).card := fun h => by
    have hp : 1 ≤ j / k := Nat.div_pos hkj (by omega)
    rw [h1 h, Finset.card_filter]; refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hc : j / k ≤ q.parts.count k <;> simp [Finset.filter_eq', Finset.mem_Icc, hp, hc]
  exact ⟨⟨h1, hz⟩, ⟨h2, hz⟩⟩
