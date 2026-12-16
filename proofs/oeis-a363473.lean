import OMAStatements.S_oeis_a363473

open OMA.S_oeis_a363473

private noncomputable abbrev P := Nat.nth Nat.Prime
private abbrev C := Nat.primeCounting'

private lemma fac {m : ℕ} (hm : 2 ≤ m) : (gpf m).Prime ∧ gpf m ∣ m := by
  obtain ⟨p, hp, e⟩ := Finset.exists_mem_eq_sup _ ((Nat.nonempty_primeFactors (n := m)).mpr (by omega)) id
  change (m.primeFactors.sup id).Prime ∧ m.primeFactors.sup id ∣ m
  rw [e]; exact ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩

private lemma gen (b : ℕ → ℕ) (hb : Set.BijOn b (Set.Ici 1) (Set.Ici 1)) (hb1 : b 1 = 1) :
    Set.BijOn (fun x : ℕ × ℕ => Tb b x.1 x.2) {x : ℕ × ℕ | 1 ≤ x.2 ∧ x.2 ≤ x.1} (Set.Ici 1) := by
  have mono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have pos {k} (hk : 1 ≤ k) : 1 ≤ b k := hb.mapsTo hk
  let idx (n k : ℕ) := n - max 2 k + C (gpf (b k))
  have row {n k} (hn : 2 ≤ n) (hk : 1 ≤ k) : Tb b n k = b k * P (idx n k) := by
    by_cases e : k = 1
    · subst k; simp [Tb, A008578, prime, idx, hb1, show n ≠ 1 by omega, gpf, C, Nat.primeCounting', P, show n - 1 - 1 = n - 2 by omega]
    have h : 2 ≤ b k := by have := pos hk; have : b k ≠ b 1 := fun h => e (hb.injOn hk (show 1 ≤ 1 by decide) h); omega
    simp [Tb, e, A061395, prime, P, idx, max_eq_right (show 2 ≤ k by omega), Nat.primeCounting_eq_primeCounting'_succ, C, Nat.primeCounting', Nat.count_succ, (fac h).1]
  have key {n k} (hn : 2 ≤ n) (hk : 1 ≤ k) : gpf (Tb b n k) = P (idx n k) := by
    have hp := Nat.prime_nth_prime (idx n k)
    rw [row hn hk, gpf, Nat.primeFactors_mul (by have := pos hk; omega) hp.ne_zero, hp.primeFactors, Finset.sup_union, Finset.sup_singleton]
    exact max_eq_right ((Nat.le_nth_count Nat.infinite_setOfPred_prime _).trans (mono.monotone (Nat.le_add_left _ _)))
  have big {n k} (hn : 2 ≤ n) (hk : 1 ≤ k) : 2 ≤ Tb b n k := by
    rw [row hn hk]; exact (Nat.prime_nth_prime _).two_le.trans (Nat.le_mul_of_pos_left _ (pos hk))
  have fst {n k} (hk : 1 ≤ k) (hkn : k ≤ n) (hn : n < 2) : Tb b n k = 1 := by
    obtain rfl : n = 1 := by omega
    obtain rfl : k = 1 := by omega
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨n, k⟩ ⟨hk, hkn⟩
    by_cases hn : 2 ≤ n
    · exact (big hn hk).trans' (by decide)
    · change 1 ≤ Tb b n k; rw [fst hk hkn (by omega)]
  · rintro ⟨n, k⟩ ⟨hk, hkn⟩ ⟨v, l⟩ ⟨hl, hlv⟩ eqn
    change Tb b n k = Tb b v l at eqn; dsimp at hk hkn hl hlv
    by_cases hn : 2 ≤ n <;> by_cases hv : 2 ≤ v
    · have eqp := (key hn hk).symm.trans ((congrArg gpf eqn).trans (key hv hl))
      rw [row hn hk, row hv hl, eqp] at eqn
      have eqk : k = l := hb.injOn hk hl (Nat.eq_of_mul_eq_mul_right (Nat.prime_nth_prime _).pos eqn)
      subst l; have := mono.injective eqp; dsimp [idx] at this; congr 1; omega
    · have := big hn hk; rw [fst hl hlv (by omega)] at eqn; omega
    · have := big hv hl; rw [fst hk hkn (by omega)] at eqn; omega
    · congr 1 <;> omega
  · intro m hm
    by_cases h : 2 ≤ m
    · obtain ⟨hp, hd⟩ := fac h
      let c := m / gpf m
      have hc : 1 ≤ c := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos
      obtain ⟨k, hk, bk⟩ := hb.surjOn hc
      have le : gpf c ≤ gpf m := Finset.sup_mono (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) (by omega))
      let n := max 2 k + (C (gpf m) - C (gpf c))
      have hn : max 2 k ≤ n := Nat.le_add_right _ _
      refine ⟨(n, k), ⟨hk, (le_max_right ..).trans hn⟩, ?_⟩
      change Tb b n k = m
      rw [row ((le_max_left ..).trans hn) hk]
      have hj : idx n k = C (gpf m) := by
        have : C (gpf c) ≤ C (gpf m) := Nat.monotone_primeCounting' le; dsimp [idx, n]; rw [bk]; omega
      rw [hj, bk, show P (C (gpf m)) = gpf m from Nat.nth_count hp, Nat.div_mul_cancel hd]
    · obtain rfl : m = 1 := by change 1 ≤ m at hm; omega
      exact ⟨(1, 1), ⟨le_rfl, le_rfl⟩, rfl⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a363473.main :=
  ⟨gen id (Set.bijOn_id _) rfl, gen⟩
