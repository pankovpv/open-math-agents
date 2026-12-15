import OMAStatements.S_oeis_a166483
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_oeis_a166483

private def cnt : List ℕ → ℕ → ℕ → ℕ
  | [], m, N => N / m
  | d :: ds, m, N => cnt ds m N - cnt ds (m.lcm d) N

private lemma cnt_eq (ds : List ℕ) (m N : ℕ) :
    ((Finset.range N).filter fun i => m ∣ i + 1 ∧ ∀ d ∈ ds, ¬ d ∣ i + 1).card = cnt ds m N := by
  induction ds generalizing m with
  | nil => simpa [cnt] using Nat.card_multiples N m
  | cons d ds ih =>
    have h1 : (((Finset.range N).filter fun i => m ∣ i + 1 ∧ ∀ x ∈ ds, ¬ x ∣ i + 1).filter
        fun i => d ∣ i + 1) = (Finset.range N).filter fun i => m.lcm d ∣ i + 1 ∧ ∀ x ∈ ds, ¬ x ∣ i + 1 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨⟨hi, hm, hds⟩, hd⟩ => ⟨hi, Nat.lcm_dvd hm hd, hds⟩,
        fun ⟨hi, hl, hds⟩ => ⟨⟨hi, (Nat.dvd_lcm_left m d).trans hl, hds⟩, (Nat.dvd_lcm_right m d).trans hl⟩⟩
    have h2 : (((Finset.range N).filter fun i => m ∣ i + 1 ∧ ∀ x ∈ ds, ¬ x ∣ i + 1).filter
        fun i => ¬ d ∣ i + 1) = (Finset.range N).filter fun i => m ∣ i + 1 ∧ ∀ x ∈ d :: ds, ¬ x ∣ i + 1 := by
      ext i; simp [and_left_comm, and_comm]
    have sp := Finset.card_filter_add_card_filter_not (s := (Finset.range N).filter
      fun i => m ∣ i + 1 ∧ ∀ x ∈ ds, ¬ x ∣ i + 1) (fun i => d ∣ i + 1)
    rw [h1, h2, ih, ih] at sp; change _ = cnt ds m N - cnt ds (m.lcm d) N; omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a166483.main) := by
  intro claim
  let W : List ℕ := [4, 6, 9, 10, 14, 15, 21, 25, 35, 49]
  have hcov : covered W.toFinset 44100 = 22164 := by
    have sp := Finset.card_filter_add_card_filter_not (s := Finset.range 44100)
      (fun i => ∃ d ∈ W.toFinset, d ∣ i + 1)
    rw [show ((Finset.range 44100).filter fun i => ¬ ∃ d ∈ W.toFinset, d ∣ i + 1) =
        (Finset.range 44100).filter fun i => 1 ∣ i + 1 ∧ ∀ d ∈ W, ¬ d ∣ i + 1 by ext i; simp,
      cnt_eq, Finset.card_range, Finset.card_filter] at sp
    change covered W.toFinset 44100 + cnt W 1 44100 = 44100 at sp
    have : cnt W 1 44100 = 21936 := by decide
    omega
  have hrep b : covered W.toFinset (44100 * b) = b * covered W.toFinset 44100 := by
    have hdiv : ∀ d ∈ W.toFinset, d ∣ 44100 := by decide
    induction b with
    | zero => simp [covered]
    | succ b ih =>
      have sh i : (∃ d ∈ W.toFinset, d ∣ 44100 * b + i + 1) ↔ ∃ d ∈ W.toFinset, d ∣ i + 1 :=
        exists_congr fun d => and_congr_right fun hd => by
          rw [Nat.add_assoc]; exact Nat.dvd_add_right (dvd_mul_of_dvd_left (hdiv d hd) _)
      rw [Nat.mul_succ, covered, Finset.sum_range_add]
      simp only [sh]; rw [← covered, ← covered, ih, Nat.succ_mul]
  have hbound : ∀ᶠ N in Filter.atTop, (1847 / 3675 : ℝ) ≤ proportion 2 N :=
    Filter.eventually_atTop.2 ⟨49, fun N hN => by
      have hsub : W.toFinset ⊆ factorsThrough 2 N := fun d hd => by
        have hch : ∀ d ∈ W.toFinset, 1 ≤ d ∧ d ≤ 49 ∧ ∃ p ∈ ([2, 3, 5, 7] : List ℕ),
            ∃ q ∈ ([2, 3, 5, 7] : List ℕ), d = p * q := by decide
        have hpr : ∀ p ∈ ([2, 3, 5, 7] : List ℕ), Nat.Prime p := by decide
        obtain ⟨hp, hl, p, hpm, q, hqm, rfl⟩ := hch d hd
        have hk := (Nat.perm_primeFactorsList_mul (hpr p hpm).ne_zero (hpr q hqm).ne_zero).length_eq
        rw [Nat.primeFactorsList_prime (hpr p hpm), Nat.primeFactorsList_prime (hpr q hqm)] at hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp, hl.trans hN⟩, hk⟩
      obtain ⟨b, hb⟩ : 44100 ∣ period 2 N := (show 44100 ∣ ∏ d ∈ W.toFinset, d by decide).trans
        (Finset.prod_dvd_prod_of_subset _ _ id hsub)
      have hp : 0 < period 2 N := Finset.prod_pos fun d hd => (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hmon : covered W.toFinset (period 2 N) ≤ covered (factorsThrough 2 N) (period 2 N) :=
        Finset.sum_le_sum fun i _ => by
          split_ifs with hw hl hl
          · rfl
          · exact (hl (let ⟨d, hd, hx⟩ := hw; ⟨d, hsub hd, hx⟩)).elim
          · decide
          · rfl
      rw [hb, hrep, hcov] at hmon
      rw [proportion, le_div_iff₀ (by exact_mod_cast hp : (0 : ℝ) < period 2 N), hb]
      have : (b : ℝ) * 22164 ≤ covered (factorsThrough 2 N) (44100 * b) := by exact_mod_cast hmon
      push_cast; linarith⟩
  have bad := ge_of_tendsto (claim 2 (by decide)) hbound
  norm_num at bad
