import OMAStatements.S_oeis_a057961

-- Index each quadrant lattice point by the unique shell containing it.
open OMA.S_oeis_a057961

theorem OMA.solution : type_of% @OMA.S_oeis_a057961.main := by
  intro n _
  let k := n - 1
  let r := Nat.nth IsSumTwoSq
  have hr : StrictMono r := Nat.nth_strictMono (Set.infinite_of_forall_exists_gt fun b => ⟨(b + 1) ^ 2, ⟨b + 1, 0, by simp⟩, by nlinarith⟩)
  let shell j := {p : ℕ × ℕ // p.1 ^ 2 + p.2 ^ 2 = r j}
  let quad := {p : ℤ × ℤ // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ (r k : ℤ)}
  let f (s : Σ j : Fin (k + 1), shell j) : quad :=
    ⟨(s.2.1.1, s.2.1.2), by positivity, by positivity, by
      change (s.2.1.1 : ℤ) ^ 2 + (s.2.1.2 : ℤ) ^ 2 ≤ (r k : ℤ)
      exact_mod_cast s.2.2.le.trans (hr.monotone (Nat.le_of_lt_succ s.1.2))⟩
  have e : (Σ j : Fin (k + 1), shell j) ≃ quad := Equiv.ofBijective f ⟨by
    rintro ⟨i, ⟨⟨x, y⟩, h⟩⟩ ⟨j, ⟨⟨u, v⟩, h'⟩⟩ he
    have hp := congrArg Subtype.val he
    obtain rfl : x = u := by exact_mod_cast (show (x : ℤ) = u from congrArg Prod.fst hp)
    obtain rfl : y = v := by exact_mod_cast (show (y : ℤ) = v from congrArg Prod.snd hp)
    obtain rfl : i = j := Fin.ext (hr.injective (h.symm.trans h'))
    rfl, by
    rintro ⟨⟨x, y⟩, hx, hy, h⟩
    have hh : x.toNat ^ 2 + y.toNat ^ 2 ≤ r k := by
      exact_mod_cast (show (x.toNat : ℤ) ^ 2 + (y.toNat : ℤ) ^ 2 ≤ (r k : ℤ) by simpa [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy] using h)
    obtain ⟨j, hj⟩ := Nat.subset_range_nth (p := IsSumTwoSq) ⟨x.toNat, y.toNat, rfl⟩
    exact ⟨⟨⟨j, Nat.lt_succ_of_le (hr.le_iff_le.1 (hj.le.trans hh))⟩, ⟨(x.toNat, y.toNat), hj.symm⟩⟩,
      Subtype.ext (Prod.ext (Int.toNat_of_nonneg hx) (Int.toNat_of_nonneg hy))⟩⟩
  let (j : Fin (k + 1)) : Finite (shell j) := Finite.of_injective (fun p : shell j =>
    ((⟨p.1.1, by have := Nat.le_self_pow (by decide : 2 ≠ 0) p.1.1; have := p.2; omega⟩ : Fin (r j + 1)),
     (⟨p.1.2, by have := Nat.le_self_pow (by decide : 2 ≠ 0) p.1.2; have := p.2; omega⟩ : Fin (r j + 1))))
    fun _ _ h => Subtype.ext (Prod.ext (congrArg (·.1.1) h) (congrArg (·.2.1) h))
  change Nat.card quad = ∑ j ∈ Finset.range (k + 1), Nat.card (shell j)
  rw [Nat.card_congr e.symm, Nat.card_sigma]
  exact Fin.sum_univ_eq_sum_range (fun j => Nat.card (shell j)) (k + 1)
