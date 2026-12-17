import OMAStatements.S_oeis_a119598

-- Problem: A119598: Numbers that are repunits in four or more bases.
-- Credit: @sobrien032

open OMA.S_oeis_a119598 in
theorem OMA.solution : type_of% @OMA.S_oeis_a119598.main := by
  have rep {p b : ℕ} (hp : p.Prime) (h : IsBrazilianInBase p b) : ∃ m, 3 ≤ m ∧ p = ∑ i ∈ Finset.range m, b ^ i := by
    obtain ⟨hb1, hb2, hall⟩ := h
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ (Nat.digits_ne_nil_iff_ne_zero.2 hp.ne_zero)
    set k := (Nat.digits b p).length
    have hrep : Nat.digits b p = List.replicate k d := List.eq_replicate_iff.2 ⟨rfl, fun x hx => hall x hx d hd⟩
    have hod (m : ℕ) : Nat.ofDigits b (List.replicate m d) = d * ∑ i ∈ Finset.range m, b ^ i := by
      induction m with
      | zero => simp
      | succ m ih => rw [List.replicate_succ, Nat.ofDigits_cons, ih, Finset.sum_range_succ']; simp_rw [pow_succ' b]; rw [← Finset.mul_sum, pow_zero]; ring
    have hval : d * ∑ i ∈ Finset.range k, b ^ i = p := by have h0 := Nat.ofDigits_digits b p; rwa [hrep, hod] at h0
    have hdb : d < b := Nat.digits_lt_base hb1 hd
    have hd1 : d = 1 := (hp.eq_one_or_self_of_dvd d ⟨_, hval.symm⟩).resolve_right (by omega)
    rw [hd1, one_mul] at hval
    refine ⟨k, ?_, hval.symm⟩
    by_contra hk3
    have : k < 3 := by omega
    interval_cases k <;> simp [Finset.sum_range_succ] at hval <;> omega
  intro hG
  refine ⟨⟨by norm_num, by norm_num⟩, fun p => ⟨?_, ?_⟩⟩
  · rintro ⟨hp, b, c, hbc, hb, hc⟩
    wlog h : b < c generalizing b c
    · exact this c b hbc.symm hc hb (by omega)
    obtain ⟨m, hm, hpm⟩ := rep hp hb
    obtain ⟨n, hn, hpn⟩ := rep hp hc
    rcases hG c b n m hb.1 h hn hm (hpn.symm.trans hpm) with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact Or.inl (hpn.trans (by decide))
    · exact Or.inr (hpn.trans (by decide))
  · rintro (rfl | rfl)
    · refine ⟨?_, 2, 5, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> norm_num
    · refine ⟨?_, 2, 90, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> norm_num
