import OMAStatements.S_oeis_a133470

open Filter OMA.S_oeis_a133470
open scoped Topology

noncomputable local instance : DecidablePred flat := Classical.decPred _

private lemma rank (n : ℕ) : ⌊b (n + 1)⌋ + (Nat.count flat n : ℤ) = n := by
  induction n with
  | zero => norm_num [b, Int.floor_eq_iff]
  | succ n ih =>
    have st : b (n + 2) = b (n + 1) + ((n : ℝ) + 2) / (n + 4) := by simpa [b, Finset.sum_range_succ] using by ring
    have hlo : ⌊b (n + 1)⌋ ≤ ⌊b (n + 2)⌋ := Int.floor_mono (by rw [st]; exact le_add_of_nonneg_right (by positivity))
    have hhi : ⌊b (n + 2)⌋ < ⌊b (n + 1)⌋ + 2 := Int.floor_lt.mpr (by
      have : ((n : ℝ) + 2) / (n + 4) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      push_cast; linarith [Int.lt_floor_add_one (b (n + 1))])
    change ⌊b (n + 2)⌋ + (Nat.count flat (n + 1) : ℤ) = ↑(n + 1)
    rw [Nat.count_succ]; split_ifs with h <;> simp only [Nat.cast_add, Nat.cast_zero, Nat.cast_succ] <;>
      unfold flat at h <;> omega

private lemma b_harm (n : ℕ) : b n = n + 3 - 2 * (harmonic (n + 2) : ℝ) := by
  induction n with
  | zero => norm_num [b, harmonic_succ, harmonic_zero]
  | succ n ih =>
    rw [show b (n + 1) = b n + ((n : ℝ) + 1) / (n + 3) from Finset.sum_range_succ .., ih,
      show n + 1 + 2 = (n + 2) + 1 by omega, harmonic_succ (n + 2)]
    push_cast; field_simp; ring

private lemma inf_flat : (Set.ofPred flat).Infinite := fun hf => by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (hf.toFinset.card + 5 : ℝ))
  have hl : (hf.toFinset.card : ℝ) + 5 < Real.log (↑(n + 3 + 1) : ℝ) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr (by push_cast; linarith)
  have hh := log_add_one_le_harmonic (n + 3)
  have hr : (⌊b (n + 1)⌋ : ℝ) + Nat.count flat n = n := by exact_mod_cast rank n
  have hf' : (⌊b (n + 1)⌋ : ℝ) ≤ (n + 1 : ℕ) + 3 - 2 * (harmonic (n + 3) : ℝ) := by
    simpa [b_harm] using Int.floor_le (b (n + 1))
  have hc : (Nat.count flat n : ℝ) ≤ hf.toFinset.card := by exact_mod_cast Nat.count_le_card hf n
  push_cast at hl hf' hh; linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a133470.main := by
  have thr (n : ℕ) : 0 ≤ 2 * (harmonic (term n + 2) : ℝ) - (n + 4) ∧
      2 * (harmonic (term n + 2) : ℝ) - (n + 4) ≤ 2 / ((term n : ℝ) + 2) := by
    set j := Nat.nth flat n
    have hj : flat j := Nat.nth_mem_of_infinite inf_flat n
    unfold flat at hj
    have hr : (⌊b (j + 1)⌋ : ℝ) + n = j := by
      have := rank j; rw [Nat.count_nth_of_infinite inf_flat n] at this; exact_mod_cast this
    have hi := Int.lt_floor_add_one (b (j + 2)); rw [hj, b_harm] at hi
    have lo := Int.floor_le (b (j + 1)); conv_rhs at lo => rw [b_harm]
    rw [show j + 1 + 2 = j + 3 by omega] at lo
    change 0 ≤ 2 * (harmonic (j + 4) : ℝ) - (n + 4) ∧ 2 * (harmonic (j + 4) : ℝ) - (n + 4) ≤ 2 / (↑(j + 2) + 2)
    push_cast at hi lo ⊢
    refine ⟨by linarith, ?_⟩
    rw [show j + 4 = (j + 3) + 1 by omega, harmonic_succ]; push_cast
    rw [show (j : ℝ) + 3 + 1 = j + 2 + 2 by ring, div_eq_mul_inv]; linarith
  have ht : Tendsto term atTop atTop :=
    (tendsto_add_atTop_nat 2).comp (Nat.nth_strictMono inf_flat).tendsto_atTop
  have hinv (k : ℕ) : Tendsto (fun n => 2 / ((term n : ℝ) + k)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp ((tendsto_add_atTop_nat k).comp ht)
  have he : Tendsto (fun n => 2 * (harmonic (term n + 2) : ℝ) - (n + 4)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hinv 2) (fun n => (thr n).1) (fun n => (thr n).2)
  have hla : Tendsto (fun n : ℕ => 2 * Real.log (term n) - (n + 4)) atTop (𝓝 (-2 * Real.eulerMascheroniConstant)) := by
    convert ((he.sub (hinv 2)).sub (hinv 1)).sub ((Real.tendsto_harmonic_sub_log.comp ht).const_mul 2) using 1
    · ext n; simp only [Function.comp_apply, Nat.cast_ofNat, Nat.cast_one]
      rw [show term n + 2 = (term n + 1) + 1 by omega, harmonic_succ, harmonic_succ (term n)]; push_cast
      simp only [div_eq_mul_inv]; ring
    · ring
  have hd : Tendsto (fun n : ℕ => Real.log (term (n + 1)) - Real.log (term n)) atTop (𝓝 (1 / 2)) := by
    convert (((hla.comp (tendsto_add_atTop_nat 1)).sub hla).add_const 1).div_const 2 using 1
    · ext n; simp; ring
    · norm_num
  rw [← Real.exp_half]
  convert Real.continuous_exp.continuousAt.tendsto.comp hd using 1
  ext n; simp only [Function.comp_apply, Real.exp_sub]
  rw [Real.exp_log (by unfold term; positivity), Real.exp_log (by unfold term; positivity)]
