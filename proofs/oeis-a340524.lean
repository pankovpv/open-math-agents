import OMAStatements.S_oeis_a340524

-- Credit: @STARDUSTLC666.

open Finset Nat.Partition OMA.S_oeis_a340524

theorem OMA.solution : type_of% @OMA.S_oeis_a340524.main := by
  let P (n : ℕ) := Fintype.card n.Partition
  let O (n d : ℕ) := ∑ p : n.Partition, p.parts.count d
  let R (n d : ℕ) := ∑ j ∈ range n, if d ∣ n - j then P j else 0
  have hcnt n d (hd : 0 < d) : O n d = R n d := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : d ≤ n
      · have he : O n d = O (n - d) d + P (n - d) := by
          let e := partitionWithPartEquiv (n := n) hd hn
          have sp := Fintype.sum_subtype_add_sum_subtype (fun p : n.Partition => d ∈ p.parts) (fun p => p.parts.count d)
          rw [show (∑ p : {p : n.Partition // d ∉ p.parts}, p.1.parts.count d) = 0 from
            sum_eq_zero fun p _ => Multiset.count_eq_zero.mpr p.2, add_zero] at sp
          calc O n d = ∑ p : {p : n.Partition // d ∈ p.parts}, p.1.parts.count d := sp.symm
            _ = ∑ q : (n - d).Partition, (e.symm q).1.parts.count d := (e.symm.sum_comp _).symm
            _ = _ := by simp [e, O, P, sum_add_distrib]
        have hr m : R (m + d) d = R m d + P m := by
          dsimp only [R]; rw [sum_range_add]; congr 1
          · exact sum_congr rfl fun j hj => by have := mem_range.mp hj; simp [show m + d - j = m - j + d by omega]
          · rw [sum_eq_single_of_mem 0 (mem_range.mpr hd)]
            · simp
            · intro j hj hj0
              have := mem_range.mp hj
              simp [show m + d - (m + j) = d - j by omega,
                Nat.not_dvd_of_pos_of_lt (show 0 < d - j by omega) (show d - j < d by omega)]
        rw [he, ih (n - d) (by omega)]
        simpa [Nat.sub_add_cancel hn] using (hr (n - d)).symm
      · rw [show O n d = 0 from sum_eq_zero fun p _ => Multiset.count_eq_zero.mpr fun h => hn (le_of_mem_parts h)]
        exact (sum_eq_zero fun j hj => by
          have := mem_range.mp hj
          simp [Nat.not_dvd_of_pos_of_lt (show 0 < n - j by omega) (show n - j < d by omega)]).symm
  have hconv n : A006128 n = ∑ j ∈ range n, (n - j).divisors.card * P j := by
    calc A006128 n = ∑ p : n.Partition, ∑ d ∈ Icc 1 n, p.parts.count d :=
          sum_congr rfl fun p _ => (Multiset.sum_count_eq_card fun d hd => mem_Icc.mpr ⟨p.parts_pos hd, le_of_mem_parts hd⟩).symm
      _ = ∑ d ∈ Icc 1 n, O n d := sum_comm
      _ = ∑ d ∈ Icc 1 n, R n d := sum_congr rfl fun d hd => hcnt n d (mem_Icc.mp hd).1
      _ = ∑ j ∈ range n, ∑ d ∈ Icc 1 n, if d ∣ n - j then P j else 0 := sum_comm
      _ = _ := sum_congr rfl fun j hj => by
        have h := mem_range.mp hj
        have pos : 0 < n - j := by omega
        rw [← sum_filter, show (Icc 1 n).filter (· ∣ n - j) = (n - j).divisors by
          ext d; simp only [mem_filter, mem_Icc, Nat.mem_divisors]
          exact ⟨fun hu => ⟨hu.2, pos.ne'⟩, fun hu =>
            ⟨⟨Nat.pos_of_dvd_of_pos hu.1 pos, (Nat.le_of_dvd pos hu.1).trans (by omega)⟩, hu.1⟩⟩]
        simp
  have hno1 j : P (j + 1) = A002865 (j + 1) + P j := by
    have hc : (univ.filter fun p : (j + 1).Partition => 1 ∈ p.parts).card = P j := by
      rw [← Fintype.card_subtype]
      simpa [P] using Fintype.card_congr (partitionWithPartEquiv (n := j + 1) (a := 1) (by omega) (by omega))
    have h := univ.card_filter_add_card_filter_not (fun p : (j + 1).Partition => 1 ∈ p.parts)
    rw [hc] at h; simpa [A002865, P, add_comm] using h.symm
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hrow : ∑ k ∈ Icc 1 (m + 1), T (m + 1) k = ∑ j ∈ range (m + 1), (m + 1 - j).divisors.card * A002865 j := by
    rw [← Ico_add_one_right_eq_Icc 1 (m + 1), sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    exact sum_congr rfl fun j hj => by have := mem_range.mp hj; simp [T, show m + 1 - (1 + j) + 1 = m + 1 - j by omega]
  have hadj : A006128 (m + 1) = (∑ j ∈ range (m + 1), (m + 1 - j).divisors.card * A002865 j) + A006128 m := by
    rw [hconv (m + 1), hconv m, sum_range_succ' (fun j => (m + 1 - j).divisors.card * P j),
      sum_range_succ' (fun j => (m + 1 - j).divisors.card * A002865 j)]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, show A002865 0 = P 0 by simp [A002865, P],
      hno1, Nat.mul_add, sum_add_distrib]; omega
  rw [hrow, A138137, Nat.add_sub_cancel]; omega
