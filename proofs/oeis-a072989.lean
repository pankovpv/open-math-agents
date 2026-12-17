import OMAStatements.S_oeis_a072989
open OMA.S_oeis_a072989 ArithmeticFunction

private lemma cu {m : ℕ} (hm : 0 < m) (hd : carmichael m ∣ m) : sols m = m.totient := by
  have hiff (x : ℕ) : x ^ m ≡ 1 [MOD m] ↔ m.Coprime x := by
    refine ⟨fun h => ((Nat.coprime_pow_left_iff hm x m).mp (by simpa using h.gcd_eq)).symm, fun h => ?_⟩
    obtain ⟨j, hj⟩ := hd
    have hup : (ZMod.unitOfCoprime x h.symm) ^ m = 1 :=
      (congrArg (fun k : ℕ => (ZMod.unitOfCoprime x h.symm) ^ k) hj).trans (by rw [pow_mul, pow_carmichael, one_pow])
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp
      (by simpa [Nat.cast_pow, Nat.cast_one] using congrArg Units.val hup)
  rw [sols, show ((Finset.Icc 1 m).filter fun x => x ^ m ≡ 1 [MOD m]) =
      (Finset.Ico 1 (1 + m)).filter m.Coprime by ext; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, hiff]; omega,
    Nat.filter_coprime_Ico_eq_totient]

private lemma fam (k : ℕ) : InSeq (5 * 2 ^ (k + 3)) := by
  let D := 2 ^ (k + 3)
  have hm : 0 < 5 * D := by positivity
  have hcop : Nat.Coprime 5 D := Nat.Coprime.pow_right _ (by decide)
  have hd : carmichael (5 * D) ∣ 5 * D := by
    rw [carmichael_mul hcop]
    have h5 : carmichael 5 ∣ D := (carmichael_dvd_totient 5).trans
      (by rw [Nat.totient_prime (by decide : Nat.Prime 5)]; exact pow_dvd_pow 2 (show 2 ≤ k + 3 by omega))
    have hD : carmichael D ∣ D := by
      dsimp [D]; rw [carmichael_two_pow_of_ne_two (by omega)]; exact pow_dvd_pow 2 (Nat.sub_le _ _)
    exact (Nat.lcm_dvd h5 hD).trans (dvd_mul_left _ _)
  have hphi : (5 * D).totient = 2 * D := by
    rw [Nat.totient_mul hcop, Nat.totient_prime (by decide : Nat.Prime 5)]
    change (5 - 1) * (2 ^ (k + 2 + 1)).totient = 2 * 2 ^ (k + 3)
    rw [Nat.totient_prime_pow_succ Nat.prime_two, pow_succ 2 (k + 2)]; norm_num <;> ring
  refine ⟨hm, ?_⟩
  rw [cu hm hd, hphi]
  change 2 * D ≠ Nat.gcd (5 * D) (2 * D)
  rw [Nat.gcd_mul_right, show Nat.gcd 5 2 = 1 by decide, one_mul]
  have : 0 < D := by positivity
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a072989.main) := fun h => by
  have hinf : (Set.ofPred InSeq).Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 5 * 2 ^ (k + 3))
      (fun i j hij => Nat.add_right_cancel (Nat.pow_right_injective le_rfl (show 2 ^ (i + 3) = 2 ^ (j + 3) by simpa using hij))) fam
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let n := max N 2
  have hn : 2 ≤ n := le_max_right _ _
  have hmin : n - 1 ≤ a n := (Nat.nth_strictMono hinf).le_apply
  have hge : (n : ℝ) ≤ 2 * (a n : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * a n)
  have hlt := (div_lt_iff₀ (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < n)).mp (hN n (le_max_left _ _))
  linarith
