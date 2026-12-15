import OMAStatements.S_oeis_a074882

open Finset Nat

open OMA.S_oeis_a074882 in
theorem OMA.solution : type_of% @OMA.S_oeis_a074882.main := by
  intro n hn hnot
  have hn1 : n ≠ 1 := fun h => hnot (Or.inl h)
  have hn0 : n ≠ 0 := by omega
  have htwo : n.primeFactors.Nontrivial :=
    (Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega)).mp fun h => by
      obtain ⟨p, k, hp, hk, he⟩ := (isPrimePow_nat_iff n).mp h
      exact hnot (Or.inr ⟨p, k, hp, by omega, he.symm⟩)
  obtain ⟨p, hp, q, hq, hne⟩ := htwo
  wlog hlt : p < q generalizing p q
  · exact this q hq p hp hne.symm (by omega)
  obtain ⟨hpP, hdp, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hqP, hdq, _⟩ := Nat.mem_primeFactors.mp hq
  have hpq := hpP.coprime_iff_not_dvd.mpr fun h =>
    hlt.ne ((hqP.eq_one_or_self_of_dvd p h).resolve_left hpP.ne_one)
  let B (t d : ℕ) := (Ioc t (t + d)).filter (·.Coprime n)
  have hsplit (t d e : ℕ) : (B t (d + e)).card ≤ (B t d).card + (B (t + d) e).card := by
    simp only [B, ← add_assoc, ← Ioc_union_Ioc_eq_Ioc (show t ≤ t + d by omega)
      (show t + d ≤ t + d + e by omega), filter_union]
    exact card_union_le _ _
  have hsame {t d x y : ℕ} (hx : x ∈ Ioc t (t + d)) (hy : y ∈ Ioc t (t + d))
      (h : x % d = y % d) : x = y := by
    rw [mem_Ioc] at hx hy
    rcases le_total x y with hxy | hxy
    · have := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' hxy).1 h) (by omega)
      omega
    · have := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' hxy).1 h.symm) (by omega)
      omega
  have hinj (t d : ℕ) : Set.InjOn (· % d) (B t d : Set ℕ) :=
    fun _ hx _ hy h => hsame (mem_filter.mp hx).1 (mem_filter.mp hy).1 h
  have hres {d x : ℕ} (hd : d ∣ n) (hpos : 0 < d) (hx : x.Coprime n) :
      x % d ∈ (range d).filter d.Coprime :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hpos), by
      rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec]; exact (hx.coprime_dvd_right hd).symm⟩
  have hbd {d : ℕ} (hd : d ∣ n) (t : ℕ) : (B t d).card ≤ d.totient := by
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · simp [B]
    exact card_le_card_of_injOn (· % d) (fun _ hx => hres hd hpos (mem_filter.mp hx).2) (hinj t d)
  have hstrict : (B n q).card < q.totient := by
    refine (card_le_card_of_injOn (· % q) ?_ (hinj n q)).trans_lt
      (card_erase_lt_of_mem (mem_filter.mpr ⟨mem_range.mpr hlt, hpq.symm⟩))
    intro x hx
    obtain ⟨hxI, hxC⟩ := mem_filter.mp hx
    refine mem_erase.mpr ⟨fun heq => ?_, hres hdq hqP.pos hxC⟩
    have hy : n + p ∈ Ioc n (n + q) := mem_Ioc.mpr ⟨by have := hpP.pos; omega, by omega⟩
    have hxp := hsame hxI hy (heq.trans <| by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdq, zero_add, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt hlt])
    rw [hxp] at hxC
    exact hpP.ne_one (Nat.eq_one_of_dvd_coprimes hxC (dvd_add hdp dvd_rfl) hdp)
  have htile : ∀ R : Finset ℕ, (∀ d ∈ R, d ∣ n) → ∀ t, (B t (∑ d ∈ R, d)).card ≤ ∑ d ∈ R, d.totient := by
    intro R; induction R using Finset.induction_on with
    | empty => simp [B]
    | insert d R hd ih =>
      intro hR t
      rw [sum_insert hd, sum_insert hd]
      exact (hsplit ..).trans (Nat.add_le_add (hbd (hR d (mem_insert_self d R)) t)
        (ih (fun e he => hR e (mem_insert_of_mem he)) (t + d)))
  let D := n.divisors
  let R := (D.erase n).erase q
  have hnD : n ∈ D := Nat.mem_divisors_self n hn0
  have hqD : q ∈ D.erase n := mem_erase.mpr
    ⟨fun h => hpP.coprime_iff_not_dvd.mp hpq (h ▸ hdp), Nat.mem_divisors.mpr ⟨hdq, hn0⟩⟩
  have hsig : ArithmeticFunction.sigma 1 n = n + (q + ∑ d ∈ R, d) := by
    rw [ArithmeticFunction.sigma_one_apply, ← add_sum_erase D _ hnD, ← add_sum_erase _ _ hqD]
  have htot : n = n.totient + (q.totient + ∑ d ∈ R, d.totient) := by
    conv_lhs => rw [← Nat.sum_totient n]
    rw [← add_sum_erase D _ hnD, ← add_sum_erase _ _ hqD]
  have h1 := hsplit 0 n (q + ∑ d ∈ R, d)
  have h2 := hsplit n q (∑ d ∈ R, d)
  have h3 := hbd dvd_rfl 0
  have h4 := htile R (fun _ hd => Nat.dvd_of_mem_divisors (mem_of_mem_erase (mem_of_mem_erase hd))) (n + q)
  have h5 : a n = (B 0 (ArithmeticFunction.sigma 1 n)).card := by unfold a B; rw [zero_add]; congr 1
  simp only [zero_add] at h1
  rw [h5, hsig]
  omega
