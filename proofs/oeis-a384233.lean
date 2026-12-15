import OMAStatements.S_oeis_a384233
import Mathlib

-- Proof: the largest odd noncomposite divisor d of m is the 2nd divisor iff d is the least
-- prime factor of m; then m is odd and every prime factor of m is odd, at most d and at least
-- the least prime factor d, so m is a power p^j (j >= 1) of the odd prime p = d. Conversely
-- such an m has largest odd noncomposite divisor p and the only smaller divisor is 1. So the
-- numbers with the property for k = 2 are exactly the powers of odd primes other than 1, and
-- since 1 is the least power of an odd prime, the (n-1)-th of the former is the n-th of the
-- latter (compared through Nat.count).

open Classical OMA.S_oeis_a384233 in
theorem OMA.solution : type_of% @OMA.S_oeis_a384233.main := by
  have hchar (m : ℕ) : hasProperty 2 m ↔ IsOddPrimePower m ∧ m ≠ 1 := by
    constructor
    · rintro ⟨hm, d, ⟨hdm, hdodd, hdnc, hmax⟩, hcard⟩
      have hm0 : m ≠ 0 := hm.ne'
      have hdvd := Nat.dvd_of_mem_divisors hdm
      have hd1 : d ≠ 1 := by
        rintro rfl
        rw [show m.divisors.filter (· < 1) = ∅ by simp [Finset.filter_eq_empty_iff]; aesop] at hcard
        simp at hcard
      have hdp := hdnc.resolve_left hd1
      have hm1 : m ≠ 1 := fun h => hd1 (Nat.dvd_one.1 (h ▸ hdvd))
      have hq := Nat.minFac_prime hm1
      have hqd := Nat.minFac_le_of_dvd hdp.two_le hdvd
      have hqeq : m.minFac = d := by
        by_contra hne
        have h2 := Finset.card_le_card (show ({1, m.minFac} : Finset ℕ) ⊆ m.divisors.filter (· < d) by
          simp [Finset.insert_subset_iff, hm0, hdp.one_lt, lt_of_le_of_ne hqd hne, Nat.minFac_dvd])
        rw [Finset.card_pair hq.one_lt.ne] at h2; omega
      have hodd : ¬ 2 ∣ m := fun h2 => by
        have := Nat.minFac_le_of_dvd le_rfl h2; have := hq.two_le
        exact absurd ((by omega : d = 2) ▸ hdodd) (by decide)
      exact ⟨⟨d, _, hdp, hdodd, Nat.eq_prime_pow_of_unique_prime_dvd hm0 fun {r} hr hrm => by
        have h1 := hmax r (Nat.mem_divisors.2 ⟨hrm, hm0⟩) (hr.odd_of_ne_two fun h => hodd (h ▸ hrm)) (Or.inr hr)
        have h2 := Nat.minFac_le_of_dvd hr.two_le hrm; omega⟩, hm1⟩
    · rintro ⟨⟨p, j, hp, hpo, rfl⟩, h1⟩
      have hj : j ≠ 0 := fun h => by simp [h] at h1
      have hpj : p ^ j ≠ 0 := pow_ne_zero _ hp.ne_zero
      refine ⟨Nat.pos_of_ne_zero hpj, p, ⟨Nat.mem_divisors.2 ⟨dvd_pow_self p hj, hpj⟩, hpo, Or.inr hp,
        fun e he _ hnc => hnc.elim (fun h => h ▸ hp.one_lt.le) fun hep =>
          Nat.le_of_dvd hp.pos (hep.dvd_of_dvd_pow (Nat.dvd_of_mem_divisors he))⟩, ?_⟩
      rw [show (p ^ j).divisors.filter (· < p) = {1} by
        ext e; simp only [Finset.mem_filter, Finset.mem_singleton, Nat.mem_divisors]
        refine ⟨fun ⟨⟨hdv, _⟩, hlt⟩ => ?_, fun h => h ▸ ⟨⟨one_dvd _, hpj⟩, hp.one_lt⟩⟩
        obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).1 hdv
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · rfl
        · exact absurd hlt (not_lt.2 (Nat.le_self_pow hi.ne' p)), Finset.card_singleton]
  have hinf : {m | hasProperty 2 m}.Infinite :=
    Set.infinite_of_injective_forall_mem ((Nat.pow_right_injective (by norm_num)).comp (add_left_injective 1))
      fun i => (hchar _).2 ⟨⟨3, i + 1, Nat.prime_three, by decide, rfl⟩,
        (Nat.one_lt_pow (Nat.succ_ne_zero i) (by norm_num)).ne'⟩
  intro n hn
  unfold T A061345
  have hx := Nat.nth_mem_of_infinite hinf (n - 1)
  have hQ := (hchar _).1 hx
  have hc : Nat.count IsOddPrimePower (Nat.nth (hasProperty 2) (n - 1)) = n := by
    have hx1 : 1 < Nat.nth (hasProperty 2) (n - 1) := lt_of_le_of_ne hx.1 hQ.2.symm
    rw [Nat.count_eq_card_filter_range,
      show (Finset.range (Nat.nth (hasProperty 2) (n - 1))).filter IsOddPrimePower =
        insert 1 ((Finset.range (Nat.nth (hasProperty 2) (n - 1))).filter (hasProperty 2)) by
        ext e; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range, hchar]
        by_cases he : e = 1
        · subst he; exact ⟨fun _ => Or.inl rfl, fun _ => ⟨hx1, 3, 0, Nat.prime_three, by decide, rfl⟩⟩
        · simp [he],
      Finset.card_insert_of_notMem (by simp [hchar]), ← Nat.count_eq_card_filter_range,
      Nat.count_nth_of_infinite hinf (n - 1)]
    omega
  exact (hc ▸ Nat.nth_count hQ.1).symm
