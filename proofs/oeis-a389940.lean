import OMAStatements.S_oeis_a389940

open OMA.S_oeis_a389940

private lemma mkR (A R3 R4 : ℕ) (α β : ℝ) (hA : 0 < A) (h3p : 0 < R3) (h4p : 0 < R4)
    (hg : ∀ d, (∀ i, d ∣ (![A, A, R3, R4] : Fin 4 → ℕ) i) → d = 1)
    (h3 : 3 * α ^ 2 = 4 * (A : ℝ) * R3 - (A : ℝ) ^ 2)
    (h4 : 3 * β ^ 2 = 4 * (A : ℝ) * R4 - (A : ℝ) ^ 2)
    (h34 : 3 * (α + β) ^ 2 = 4 * (R3 : ℝ) * R4) : R3 ∈ admissibleRadii := by
  refine ⟨![A, A, R3, R4], fun i => by fin_cases i <;> simp [hA, h3p, h4p],
    hg _ fun i => Finset.gcd_dvd (Finset.mem_univ i), ⟨2, rfl⟩, ![-(A : ℝ), A, 0, 0],
    ![0, 0, α * √3, -(β * √3)], fun i j hij => ?_⟩
  have hs : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> ring_nf <;> ring_nf at hs h3 h4 h34 ⊢ <;>
    simp only [hs] <;> linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a389940.main) := fun ⟨_, h⟩ => by
  obtain ⟨N, hN⟩ := h 2
  set t := 3 * N + 1 with ht
  have ha : 3 * t ^ 2 + 9 * t + 7 ∈ admissibleRadii := by
    apply mkR (3 * (t + 1) ^ 2) _ (3 * (t + 1) ^ 2 * (3 * t ^ 2 + 9 * t + 7))
      (((t : ℝ) + 1) * (3 * t + 5)) (3 * ((t : ℝ) + 1) ^ 2 * (2 * t + 3)) (by positivity) (by positivity) (by positivity)
    · intro d hd; have h0 := hd 0; have h2 := hd 2; simp at h0 h2
      have hc : Nat.Coprime (3 * (t + 1) ^ 2) (3 * t ^ 2 + 9 * t + 7) := by
        rw [← Nat.isCoprime_iff_coprime]; push_cast
        exact IsCoprime.mul_left ⟨-((t : ℤ) ^ 2 + 3 * t + 2), 1, by ring⟩
          (IsCoprime.pow_left ⟨-(3 * (t : ℤ) + 6), 1, by ring⟩)
      exact Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd h0 h2)
    all_goals (push_cast; ring)
  have hb : 3 * t ^ 2 + 9 * t + 9 ∈ admissibleRadii := by
    rw [show 3 * t ^ 2 + 9 * t + 9 = 3 * (t ^ 2 + 3 * t + 3) by ring]
    apply mkR (3 * t ^ 2) _ (t ^ 2 * (t ^ 2 + 3 * t + 3))
      (3 * (t : ℝ) * (t + 2)) ((t : ℝ) ^ 2 * (2 * t + 3)) (by positivity) (by positivity) (by positivity)
    · intro d hd; have h0 := hd 0; have h2 := hd 2; have h3 := hd 3; simp at h0 h2 h3
      have htw : Nat.Coprime (t ^ 2) (t ^ 2 + 3 * t + 3) := Nat.Coprime.pow_left _ (by
        rw [← Nat.isCoprime_iff_coprime]; push_cast
        exact ⟨1 + (N : ℤ) * (t + 3), -(N : ℤ), by rw [ht]; push_cast; ring⟩)
      have h3c : Nat.Coprime 3 (t ^ 2 * (t ^ 2 + 3 * t + 3)) := by
        rw [← Nat.isCoprime_iff_coprime]; push_cast
        exact IsCoprime.mul_right (IsCoprime.pow_right ⟨-(N : ℤ), 1, by rw [ht]; push_cast; ring⟩)
          ⟨-((t : ℤ) + 1 + 3 * N ^ 2 + 2 * N), 1, by rw [ht]; push_cast; ring⟩
      have hd3 : d ∣ 3 := by have := Nat.dvd_gcd h0 h2; rwa [Nat.gcd_mul_left, htw.gcd_eq_one, mul_one] at this
      exact Nat.dvd_one.mp (h3c.gcd_eq_one ▸ Nat.dvd_gcd hd3 h3)
    all_goals (push_cast; ring)
  have hNa : N ≤ 3 * t ^ 2 + 9 * t + 7 := by nlinarith
  by_cases h1 : 3 * t ^ 2 + 9 * t + 8 ∈ admissibleRadii
  · have := hN _ _ hNa (by omega) ha h1 (Set.disjoint_left.mpr fun x hx => by simp only [Set.mem_Ioo] at hx; omega); omega
  · have := hN _ _ hNa (by omega) ha hb (Set.disjoint_left.mpr fun x hx hx' => by
      simp only [Set.mem_Ioo] at hx; exact h1 ((show x = 3 * t ^ 2 + 9 * t + 8 by omega) ▸ hx')); omega
