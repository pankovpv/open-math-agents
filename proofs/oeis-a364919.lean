import OMAStatements.S_oeis_a364919

open OMA.S_oeis_a364919

private lemma spec (n : ℕ) :
    0 < a (n + 1) ∧ (∀ j : Fin (n + 1), a j ≠ a (n + 1)) ∧ rad (a (n + 1)) ∣ P (n + 1) := by
  rw [a]
  refine Nat.sInf_mem (s := {m | 0 < m ∧ (∀ j : Fin (n + 1), a j ≠ m) ∧ rad m ∣ P (n + 1)}) ?_
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero (Nat.succ_ne_zero n)
  have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have hpd : Nat.nth Nat.Prime i ∣ P (n + 1) := Finset.dvd_prod_of_mem _ <|
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Nat.ge_two_pow_of_testBit hi; have : i < 2 ^ i := Nat.lt_two_pow_self; omega), hi⟩
  set N := (∑ j : Fin (n + 1), a j) + 1
  refine ⟨Nat.nth Nat.Prime i ^ N, pow_pos hp.pos N, fun j hj => ?_, by
    unfold rad; rw [Nat.primeFactors_prime_pow (by omega) hp, Finset.prod_singleton]; exact hpd⟩
  have h1 : a j ≤ ∑ j : Fin (n + 1), a j := Finset.single_le_sum (f := fun j : Fin (n + 1) => a j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h2 : N < 2 ^ N := Nat.lt_two_pow_self
  have h3 : 2 ^ N ≤ Nat.nth Nat.Prime i ^ N := Nat.pow_le_pow_left hp.two_le N
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a364919.main := by
  have hinj : Function.Injective a := fun i j hij => by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩; exact (spec n).2.1 ⟨i, by omega⟩ hij
    · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩; exact (spec n).2.1 ⟨j, by omega⟩ hij.symm
  refine ⟨fun n => match n with | 0 => by rw [a]; norm_num | n + 1 => (spec n).1, hinj, fun m hm => ?_⟩
  by_contra hno; push_neg at hno
  have hmaps : Set.MapsTo (fun t => a (2 ^ t - 1)) (Set.Ici (m + 1)) (Set.Iic m) := fun t ht => by
    simp only [Set.mem_Ici, Set.mem_Iic] at ht ⊢
    have h2 : 2 ≤ 2 ^ t := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
    obtain ⟨n, hn⟩ : ∃ n, 2 ^ t - 1 = n + 1 := ⟨2 ^ t - 2, by omega⟩
    have hr : rad m ∣ P (2 ^ t - 1) := by
      have hf : (Finset.range (2 ^ t - 1)).filter (fun i => (2 ^ t - 1).testBit i) = Finset.range t := by
        ext i; rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, Nat.testBit_two_pow_sub_one]
        simp only [decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨by have : t < 2 ^ t := Nat.lt_two_pow_self; omega, h⟩⟩
      unfold P rad; rw [hf, ← Finset.prod_image (f := fun p => p) (Nat.nth_injective Nat.infinite_setOfPred_prime).injOn]
      refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => Finset.mem_image.mpr ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count (Nat.prime_of_mem_primeFactors hp)⟩
      rw [Finset.mem_range]; have := Nat.le_of_mem_primeFactors hp; have := Nat.count_le (p := Nat.Prime) (n := p); omega
    rw [hn, a]; exact Nat.sInf_le ⟨hm, fun j => hno j, hn ▸ hr⟩
  obtain ⟨x, _, y, _, hxy, he⟩ := (Set.Ici_infinite _).exists_ne_map_eq_of_mapsTo hmaps (Set.finite_Iic m)
  have h1 := hinj he
  have hx2 : 1 ≤ 2 ^ x := Nat.one_le_two_pow
  have hy2 : 1 ≤ 2 ^ y := Nat.one_le_two_pow
  have : 2 ^ x = 2 ^ y := by omega
  exact hxy (Nat.pow_right_injective (le_refl 2) this)
