import OMAStatements.S_oeis_a065105

open OMA.S_oeis_a065105

private def test (B : ℕ) : ℕ → ℕ → Bool
  | 0, m => decide (m ≤ 1)
  | t + 1, m => decide (m ≤ 1) || (List.range B).any fun k =>
      decide (1 < Nat.fib k ∧ Nat.fib k ∣ m) && test B t (m / Nat.fib k)

private def term (m : ℕ) : Bool := decide (0 < m) && !test 11 6 m
private def value (i : ℕ) := ((List.range 67).filter term).getD (i - 1) 0

private lemma test_ok (B t m : ℕ) (hB : m < Nat.fib B) (ht : m < 2 ^ (t + 1)) :
    test B t m = true ↔ IsFibProduct m := by
  have sm {x : ℕ} (hx : x ≤ 1) : IsFibProduct x := by interval_cases x; exact ⟨[0], by simp, rfl⟩; exact ⟨[], by simp, rfl⟩
  induction t generalizing m with
  | zero =>
    have h : m ≤ 1 := by simpa using ht
    simp [test, h, sm h]
  | succ t ih =>
    by_cases hm : m ≤ 1; · simp [test, hm, sm hm]
    simp only [test, decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true, hm, false_or]
    have desc (f : ℕ) (hf : 1 < f) : test B t (m / f) = true ↔ IsFibProduct (m / f) :=
      ih _ ((Nat.div_le_self _ _).trans_lt hB) ((Nat.div_lt_iff_lt_mul (by omega)).mpr
        (ht.trans_le (by rw [pow_succ _ (t + 1)]; exact Nat.mul_le_mul_left _ hf)))
    refine ⟨fun ⟨k, _, ⟨hf, hd⟩, ac⟩ => ?_, fun ⟨l, hl, he⟩ => ?_⟩
    · obtain ⟨l, hl, eq⟩ := (desc _ hf).mp ac
      exact ⟨Nat.fib k :: l, by simpa using And.intro (show ∃ i, Nat.fib i = Nat.fib k from ⟨k, rfl⟩) hl, by rw [List.prod_cons, eq, Nat.mul_div_cancel' hd]⟩
    · obtain ⟨f, hfm, hgt⟩ : ∃ f ∈ l, 1 < f := by
        by_contra! hall; exact (show 1 < m by omega).not_ge (by simpa [he] using l.prod_le_pow_card 1 hall)
      obtain ⟨k, rfl⟩ := hl f hfm
      have hd : Nat.fib k ∣ m := he ▸ List.dvd_prod hfm
      have hk : k < B := by by_contra! ge; have := Nat.fib_mono ge; have := Nat.le_of_dvd (by omega : 0 < m) hd; omega
      refine ⟨k, hk, ⟨hgt, hd⟩, (desc _ hgt).mpr ⟨l.erase (Nat.fib k), fun g hg => hl g (List.mem_of_mem_erase hg), ?_⟩⟩
      rw [← he, ← List.prod_erase hfm, Nat.mul_div_cancel_left _ (by omega)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a065105.main) := by
  classical
  have tiff (m : ℕ) (hm : m < 89) : term m = true ↔ 0 < m ∧ ¬ IsFibProduct m := by
    simp [term, ← test_ok 11 6 m hm (by omega)]
  have pval (i : ℕ) (hi : i < 29) : a (i + 1) = value (i + 1) := by
    have cert : ∀ j < 29, let m := value (j + 1); m < 67 ∧ term m = true ∧ Nat.count (fun k => term k = true) m = j := by decide +kernel
    obtain ⟨hm, hp, hc⟩ := cert i hi
    let m := value (i + 1)
    have he : Nat.count (fun k => 0 < k ∧ ¬ IsFibProduct k) m = i := by
      rw [← hc, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]; congr 1
      exact Finset.filter_congr fun k hk => (tiff k (by have := Finset.mem_range.mp hk; dsimp [m] at *; omega)).symm
    change Nat.nth (fun k => 0 < k ∧ ¬ IsFibProduct k) (i + 1 - 1) = m
    rw [Nat.add_sub_cancel, ← he]
    exact Nat.nth_count (p := fun k => 0 < k ∧ ¬ IsFibProduct k) ((tiff m (by omega)).mp hp)
  have h28 : a 28 = 62 := (pval 27 (by decide)).trans (by decide)
  have h29 : a (28 + 1) = 66 := (pval 28 (by decide)).trans (by decide)
  intro h; have := h.2 28 (by decide); omega
