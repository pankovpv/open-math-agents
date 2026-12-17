import OMAStatements.S_oeis_a133835

open OMA.S_oeis_a133835

/-! Every admissible seed's sequence passes through a large prime containing every
decimal digit at least twice (Dirichlet's theorem for primes ending in a block that
holds each digit twice), so it meets the sequence from 11. Same argument as the
merged proof of A131194, with two shared digits instead of three. -/

private lemma reaches (q s : ℕ) (hq : q.Prime) (hs : 10 ≤ s) (hsq : s ≤ q)
    (hc : ∀ p, 10 ≤ p → 2 ≤ commonDigitCount p q) : ∃ i, term s i = q := by
  have tn : ∀ u i, term (nextPrime u) i = term u (i + 1) := fun u i => by
    induction i with | zero => rfl | succ i hi => simp only [term, hi]
  induction h : q - s using Nat.strong_induction_on generalizing s with
  | h d ih =>
    by_cases heq : s = q
    · exact ⟨0, heq⟩
    have hq' : q ∈ {r | s < r ∧ r.Prime ∧ 2 ≤ commonDigitCount s r} := ⟨by omega, hq, hc s hs⟩
    have hlt : s < nextPrime s := (Nat.sInf_mem ⟨q, hq'⟩).1
    obtain ⟨i, hi⟩ := ih (q - nextPrime s) (by omega) (nextPrime s) (by omega) (csInf_le' hq') rfl
    exact ⟨i + 1, (tn s i).symm.trans hi⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a133835.main := fun seed _ hseed => by
  let M := 123456789012345678901
  obtain ⟨q, hb, hp, hm⟩ := Nat.forall_exists_prime_gt_and_modEq (max seed 11) (q := 10 ^ 21) (a := M)
    (by decide) (by decide)
  have hcnt : ∀ d < 10, 2 ≤ (Nat.digits 10 q).count d := fun d hd => by
    have heq : M + 10 ^ 21 * (q / 10 ^ 21) = q := by
      rw [← Eq.trans hm (by decide : M % 10 ^ 21 = M)]; exact Nat.mod_add_div q (10 ^ 21)
    have hds : Nat.digits 10 q = Nat.digits 10 M ++ Nat.digits 10 (q / 10 ^ 21) := by
      rw [Nat.digits_append_digits (by decide), show (Nat.digits 10 M).length = 21 from by decide, heq]
    have hM : 2 ≤ (Nat.digits 10 M).count d := by interval_cases d <;> decide
    rw [hds, List.count_append]; omega
  have hc : ∀ p, 10 ≤ p → 2 ≤ commonDigitCount p q := fun p h10 => by
    let ds := (Nat.digits 10 p).take 2
    have hs : ds.Sublist (Nat.digits 10 p) := List.take_sublist ..
    have hl : ds.length = 2 := by
      rw [List.length_take, min_eq_left]
      exact (Nat.lt_digits_length_iff (by decide) p).2 (by simpa using h10)
    have hsum : (∑ d ∈ Finset.range 10, ds.count d) = ds.length := by
      simpa only [Multiset.coe_count, Multiset.coe_card] using
        Multiset.sum_count_eq_card (s := Finset.range 10) (m := (ds : Multiset ℕ))
          (fun d hd => Finset.mem_range.mpr (Nat.digits_lt_base (by decide) (hs.subset (by simpa using hd))))
    rw [← hl, ← hsum]
    exact Finset.sum_le_sum fun d hd =>
      le_min (hs.count_le d) (List.count_le_length.trans (by simpa only [hl] using hcnt d (Finset.mem_range.mp hd)))
  obtain ⟨i, hi⟩ := reaches q seed hp hseed ((le_max_left _ _).trans hb.le) hc
  obtain ⟨j, hj⟩ := reaches q 11 hp (by decide) ((le_max_right _ _).trans hb.le) hc
  exact ⟨i, j, by simpa only [hi] using hp, hi.trans hj.symm⟩
