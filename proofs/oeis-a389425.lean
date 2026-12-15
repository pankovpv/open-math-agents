import OMAStatements.S_oeis_a389425

open OMA.S_oeis_a389425 Filter Topology

theorem OMA.solution : type_of% @OMA.S_oeis_a389425.main := by
  classical
  have hgp i : eligible (35 * i + 16) := by
    have h7 : 7 ∣ 6 * (35 * i + 16) - 5 := ⟨30 * i + 13, by omega⟩
    have h5 : 5 ∣ 6 * (35 * i + 16) - 1 := ⟨42 * i + 19, by omega⟩
    exact ⟨by omega, Nat.not_prime_of_dvd_of_lt h7 (by decide) (by omega),
      by omega, Nat.not_prime_of_dvd_of_lt h5 (by decide) (by omega)⟩
  have hinf : (Set.ofPred eligible).Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun i => 35 * i + 16) (fun _ _ h => by dsimp only at h; omega) hgp
  have hle i : term i ≤ 35 * i + 16 :=
    Nat.nth_le_of_strictMonoOn_of_mapsTo (p := eligible) (fun j => 35 * j + 16) (fun j _ => hgp j) (fun _ _ _ _ h => by dsimp only; omega)
  have hmono : StrictMono term := Nat.nth_strictMono hinf
  let wp i := if (6 * term i + 1).Prime then 6 * term i + 1 else 6 * term i + 5
  have hwb i : 6 * term i + 1 ≤ wp i ∧ wp i ≤ 6 * term i + 5 := by dsimp [wp]; split <;> omega
  have hexc N : N - units N ≤ Nat.primeCounting (400 * N) := by
    let gaps := (Finset.range N).filter fun i => term (i + 1) - term i ≠ 1
    have hsp : gaps.card + units N = N := by
      simpa [units, gaps, add_comm] using Finset.card_filter_add_card_filter_not (s := Finset.range N) (p := fun i => term (i + 1) - term i = 1)
    have hcnt : Nat.primeCounting (400 * N) = ((Finset.range (400 * N + 1)).filter Nat.Prime).card :=
      Nat.count_eq_card_filter_range _ _
    rw [hcnt, show N - units N = gaps.card by omega]
    refine Finset.card_le_card_of_injOn wp (fun i hi => ?_) fun i _ j _ he => ?_
    · obtain ⟨hiN, hg⟩ := Finset.mem_filter.1 hi
      have hlt := Finset.mem_range.1 hiN; have hb := (hwb i).2; have hv := hle i
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
      have ht : eligible (term i) := Nat.nth_mem_of_infinite hinf i
      obtain ⟨hmin, _, _, _⟩ := ht
      dsimp [wp]; split_ifs with hp
      · exact hp
      · by_contra hq
        have hgood : eligible (term i + 1) := by
          unfold eligible
          rw [show 6 * (term i + 1) - 5 = 6 * term i + 1 by omega, show 6 * (term i + 1) - 1 = 6 * term i + 5 by omega]
          exact ⟨by omega, hp, by omega, hq⟩
        have hc : Nat.count eligible (term i + 1) = i + 1 := Nat.count_nth_succ_of_infinite hinf i
        have he : term (i + 1) = term i + 1 := by rw [← hc]; exact Nat.nth_count hgood
        omega
    · have hi := hwb i; have hj := hwb j
      rcases lt_trichotomy i j with h | h | h
      · have := hmono h; omega
      · exact h
      · have := hmono h; omega
  have hpr : Tendsto (fun N : ℕ => (Nat.primeCounting (400 * N) : ℝ) / N) atTop (𝓝 0) := by
    have hx : Tendsto (fun N : ℕ => (400 : ℝ) * N) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ ((Real.tendsto_log_atTop.comp hx).const_div_atTop ((Real.log 4 + 1) * 400))
    filter_upwards [hx.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num)), eventually_ge_atTop 1] with n hc hn
    have hfl : ⌊400 * (n : ℝ)⌋₊ = 400 * n := by exact_mod_cast Nat.floor_natCast (400 * n)
    rw [hfl] at hc; refine (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).2 ?_
    calc _ ≤ (Real.log 4 + 1) * (400 * (n : ℝ)) / Real.log (400 * (n : ℝ)) := hc
      _ = _ := by dsimp only [Function.comp_apply]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpr) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hu : units n ≤ n := (Finset.card_filter_le ..).trans_eq (Finset.card_range _)
    have hh : ((n - units n : ℕ) : ℝ) ≤ Nat.primeCounting (400 * n) := by exact_mod_cast hexc n
    rw [Nat.cast_sub hu] at hh
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']; linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hu : units n ≤ n := (Finset.card_filter_le ..).trans_eq (Finset.card_range _)
    rw [div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)]
    simpa using (show (units n : ℝ) ≤ n by exact_mod_cast hu)
