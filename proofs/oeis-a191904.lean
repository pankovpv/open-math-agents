import OMAStatements.S_oeis_a191904
import Mathlib

open Filter Topology OMA.S_oeis_a191904

private lemma seq (k N : ℕ) (hk : 1 ≤ k) :
    ∑ n ∈ Finset.Icc 1 N, (T n k : ℝ) / n = (harmonic N : ℝ) - (harmonic (N / k) : ℝ) := by
  have filt : (Finset.Icc 1 N).filter (k ∣ ·) = (Finset.Icc 1 (N / k)).image (k * ·) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, m, rfl⟩
      exact ⟨m, ⟨by rcases Nat.eq_zero_or_pos m with rfl | h; simp at h1; exact h,
        by rw [Nat.le_div_iff_mul_le (by omega)]; linarith [mul_comm k m]⟩, rfl⟩
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨by nlinarith, by rw [Nat.le_div_iff_mul_le (by omega)] at h2; linarith [mul_comm k m]⟩, dvd_mul_right _ _⟩
  have h1 : ∀ n ∈ Finset.Icc 1 N, (T n k : ℝ) / n = 1 / n - (if k ∣ n then (k : ℝ) / n else 0) := fun n _ => by
    unfold T; split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_filter, filt,
    Finset.sum_image fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (by omega) h]
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
  have : (k : ℝ) ≠ 0 := by positivity
  push_cast; field_simp

private lemma rt (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun N : ℕ => ((N : ℝ) + 1) / ((N / k : ℕ) + 1)) atTop (𝓝 (k : ℝ)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hlow : Tendsto (fun N : ℕ => (k : ℝ) * ((N : ℝ) / (N + k))) atTop (𝓝 (k : ℝ)) := by
    simpa using (tendsto_natCast_div_add_atTop (k : ℝ)).const_mul (k : ℝ)
  have hup : Tendsto (fun N : ℕ => (k : ℝ) * (1 + 1 / (N : ℝ))) atTop (𝓝 (k : ℝ)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat).const_mul (k : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards with N
    have hq : ((N / k : ℕ) : ℝ) * k ≤ N := by exact_mod_cast Nat.div_mul_le_self N k
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 : (N : ℝ) < k * (((N / k : ℕ) : ℝ) + 1) := by
      have : (N : ℝ) < ((N / k : ℕ) : ℝ) * k + k := by exact_mod_cast Nat.lt_div_mul_add (a := N) (b := k) (by omega)
      nlinarith
    rw [div_le_iff₀ (by positivity),
      show (k : ℝ) * (1 + 1 / (N : ℝ)) * (((N / k : ℕ) : ℝ) + 1) = k * (((N / k : ℕ) : ℝ) + 1) * (N + 1) / N by field_simp,
      le_div_iff₀ (by linarith)]
    nlinarith

theorem OMA.solution : type_of% @OMA.S_oeis_a191904.main := by
  intro k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have e (N : ℕ) : ∑ n ∈ Finset.Icc 1 N, (T n k : ℝ) / n =
      ((harmonic N : ℝ) - Real.log ((N : ℝ) + 1)) -
        ((harmonic (N / k) : ℝ) - Real.log (((N / k : ℕ) : ℝ) + 1)) +
        Real.log (((N : ℝ) + 1) / (((N / k : ℕ) : ℝ) + 1)) := by
    rw [seq k N hk, Real.log_div (by positivity) (by positivity)]; ring
  simp_rw [e]
  have h1 := Real.tendsto_harmonic_sub_log_add_one
  have := (h1.sub (h1.comp (Nat.tendsto_div_const_atTop (n := k) (by omega)))).add ((rt k hk).log (by positivity))
  rw [sub_self, zero_add] at this
  convert this using 2; simp [Function.comp]
