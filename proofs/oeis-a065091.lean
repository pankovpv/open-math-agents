import OMAStatements.S_oeis_a065091

open Finset OMA.S_oeis_a065091 Fin.NatCast

private lemma ht1 : (∑ j ∈ range 12, ((198139 + j : ℕ) : ZMod 19) ^ 6) = 13 := by decide
private lemma ht2 : (∑ j ∈ range 12, ((198139 + j : ℕ) : ZMod 10429) ^ 18) = 13 := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a065091.main) := fun h => by
  have ss (p b u t : ℕ) [Fact p.Prime] (ht : 0 < t) (ht' : t < p - 1) (hm : b * p = 198151)
      (he : (p - 1) * u + t = 198150) (htl : (∑ j ∈ range 12, ((198139 + j : ℕ) : ZMod p) ^ t) = 13) :
      (∑ j ∈ Icc (1 : ℕ) 198138, (j : ZMod p) ^ 198150) = (198138 : ℕ) := by
    have sR : (∑ j ∈ range p, (j : ZMod p) ^ t) = 0 := by
      cases p with
      | zero => exact absurd rfl (Fact.out : Nat.Prime 0).ne_zero
      | succ p =>
        have := FiniteField.sum_pow_lt_card_sub_one (ZMod (p + 1)) t (by simpa using ht')
        change (∑ x : Fin (p + 1), x ^ t) = 0 at this
        change (∑ j ∈ range (p + 1), (j : Fin (p + 1)) ^ t) = 0
        simpa only [← Fin.sum_univ_eq_sum_range, Fin.cast_val_eq_self] using this
    have sB : ∀ k, (∑ j ∈ range (k * p), (j : ZMod p) ^ t) = 0 := fun k => by
      induction k with | zero => simp | succ k ih => rw [Nat.succ_mul, sum_range_add, ih]; simpa [Nat.cast_add, Nat.cast_mul] using sR
    have hw := sB b
    rw [hm, show (198151 : ℕ) = 198139 + 12 by decide, sum_range_add, htl] at hw
    have h0 : (198151 : ZMod p) = 0 := by change ((198151 : ℕ) : ZMod p) = 0; rw [← hm, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    have hp : (∑ j ∈ range 198139, (j : ZMod p) ^ t) = 198138 := add_right_cancel (hw.trans (by convert h0 using 1; norm_num : (198138 : ZMod p) + 13 = 0).symm)
    rw [← he]
    simp_rw [show ∀ x : ZMod p, x ^ ((p - 1) * u + t) = x ^ t from fun x => by
      by_cases hx : x = 0
      · simp [hx, ht.ne', show (p - 1) * u + t ≠ 0 by omega]
      · rw [pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]]
    have hcut := sum_range_add_sum_Ico (fun j : ℕ => (j : ZMod p) ^ t) (show 1 ≤ 198139 by decide)
    rw [show Ico 1 198139 = (Icc 1 198138 : Finset ℕ) from Ico_add_one_right_eq_Icc 1 198138, sum_range_one, Nat.cast_zero, zero_pow ht.ne', zero_add] at hcut
    exact hcut.trans hp
  have hwit : Cond 198139 198151 := by
    have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
    have : Fact (Nat.Prime 10429) := ⟨by norm_num⟩
    change (∑ j ∈ Icc 1 (198139 - 1), j ^ (198151 - 1)) ≡ 198139 - 1 [MOD 198151]
    rw [show (198139 : ℕ) - 1 = 198138 by decide, show (198151 : ℕ) - 1 = 198150 by decide, show (198151 : ℕ) = 19 * 10429 by decide]
    refine (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 19 10429)).mp ⟨?_, ?_⟩
    · exact (ZMod.natCast_eq_natCast_iff _ _ 19).mp (by push_cast; exact ss 19 10429 11008 6 (by decide) (by decide) (by decide) (by decide) ht1)
    · exact (ZMod.natCast_eq_natCast_iff _ _ 10429).mp (by push_cast; exact ss 10429 19 19 18 (by decide) (by decide) (by decide) (by decide) ht2)
  let i := Nat.count Nat.Prime 198139
  have hi : Nat.nth Nat.Prime i = 198139 := Nat.nth_count (by norm_num)
  have hlg : 198139 < Nat.nth Nat.Prime (i + 1) := hi ▸ Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
  have hnx : 198151 < Nat.nth Nat.Prime (i + 1) := by
    by_contra! hle; have hpr := Nat.prime_nth_prime (i + 1)
    generalize Nat.nth Nat.Prime (i + 1) = q at hle hlg hpr; interval_cases q <;> norm_num at hpr
  have hall := h (i + 1) (Nat.succ_pos i)
  rw [Nat.add_sub_cancel, hi] at hall
  exact hall.2 198151 (by decide) (by decide) hnx hwit
