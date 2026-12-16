import OMAStatements.S_oeis_a129654
import Mathlib

open OMA.S_oeis_a129654 PowerSeries Finset

private theorem pol_eq (t k : ℕ) : polygonal (t + 2) (k + 1) = ((t * (k * (k + 1) / 2) + k + 1 : ℕ) : ℤ) := by
  obtain ⟨T, hT⟩ : ∃ T, k * (k + 1) / 2 = T := ⟨_, rfl⟩
  have h2 : (2 : ℤ) * T = k * (k + 1) := by
    rw [← hT]; exact_mod_cast Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)
  rw [hT]
  have key : ((k + 1 : ℕ) : ℤ) * ((((t + 2 : ℕ) : ℤ) - 2) * (k + 1 : ℕ) - (((t + 2 : ℕ) : ℤ) - 4)) =
      2 * ((t * T + k + 1 : ℕ) : ℤ) := by push_cast; linear_combination (-(t : ℤ)) * h2
  change _ / 2 = _; rw [key]; exact Int.mul_ediv_cancel_left _ two_ne_zero

private theorem inv_eq (d : ℕ) (hd : 0 < d) :
    ((1 : ℚ⟦X⟧) - X ^ d)⁻¹ = PowerSeries.mk (fun i => if d ∣ i then (1 : ℚ) else 0) := by
  symm; apply (PowerSeries.eq_inv_iff_mul_eq_one (by simp [hd.ne'])).2
  ext n; simp only [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk, coeff_one]
  by_cases h0 : n = 0
  · subst n; simp [hd.ne']
  · by_cases hdn : d ≤ n
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hdn; simp [hd.ne']
    · have hnd : ¬ d ∣ n := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h0) (by omega)
      simp [hnd, hdn, h0]

theorem OMA.solution : type_of% @OMA.S_oeis_a129654.main := by
  intro n _
  have tri (k : ℕ) (hk : 1 ≤ k) : 0 < k * (k + 1) / 2 := by have := Nat.mul_le_mul hk (show 2 ≤ k + 1 by omega); omega
  let S := (Icc 1 n).filter fun k => k + 1 ≤ n ∧ k * (k + 1) / 2 ∣ n - (k + 1)
  have ha : a n = S.card := by
    let g : ℕ → ℕ × ℕ := fun k => ((n - (k + 1)) / (k * (k + 1) / 2) + 2, k + 1)
    have hset : {p : ℕ × ℕ | 1 < p.1 ∧ 1 < p.2 ∧ polygonal p.1 p.2 = n} = g '' (S : Set ℕ) := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro ⟨m, r⟩ ⟨hm, hr, hp⟩
        obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
        obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
        have hk : 1 ≤ k := by omega
        rw [pol_eq] at hp; have hp' : t * (k * (k + 1) / 2) + k + 1 = n := by exact_mod_cast hp
        have hsub : n - (k + 1) = t * (k * (k + 1) / 2) := by omega
        exact ⟨k, mem_coe.2 (mem_filter.2 ⟨mem_Icc.2 ⟨hk, by omega⟩, by omega, Dvd.intro_left t hsub.symm⟩),
          by simp [g, hsub, Nat.mul_div_cancel _ (tri k hk)]⟩
      · rintro ⟨m, r⟩ ⟨k, hk, he⟩
        obtain ⟨hkI, hk2, c, hc⟩ := mem_filter.1 (mem_coe.1 hk)
        have hk1 := (mem_Icc.1 hkI).1
        have hT := tri k hk1
        simp only [g, hc, Nat.mul_div_cancel_left _ hT] at he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        refine ⟨by omega, by omega, ?_⟩
        rw [pol_eq, show c * (k * (k + 1) / 2) + k + 1 = n by rw [Nat.mul_comm, ← hc, add_assoc, Nat.sub_add_cancel hk2]]
    show Set.ncard _ = _; rw [hset, Set.ncard_image_of_injective _ (fun x y h => by have := congrArg Prod.snd h; dsimp [g] at this; omega), Set.ncard_coe_finset]
  rw [ha, natCast_card_filter, map_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [inv_eq _ (tri k (mem_Icc.mp hk).1), show (X : ℚ⟦X⟧) * X ^ k = X ^ (k + 1) by ring, coeff_X_pow_mul', coeff_mk]
  split_ifs <;> simp_all
