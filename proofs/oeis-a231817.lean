import OMAStatements.S_oeis_a231817
open Finset Filter OMA.S_oeis_a231817

private def Z (k : ℕ) : Finset ℕ := (range (10 ^ k)).filter fun n => 0 ∉ Nat.digits 10 n

private lemma cz (k : ℕ) : (Z k).card + 1 ≤ 2 * 9 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hmap : ((Z (k + 1)).erase 0).card ≤ (Z k ×ˢ Ico 1 10).card :=
      card_le_card_of_injOn (fun n => (n / 10, n % 10)) (fun n hn => by
        obtain ⟨hn0, hn⟩ := mem_erase.mp hn
        obtain ⟨hnlt, hd⟩ := mem_filter.mp hn
        rw [Nat.digits_eq_cons_digits_div (by decide) hn0] at hd
        simp only [List.mem_cons, not_or] at hd
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (by decide)).mpr
          (by simpa [pow_succ] using hnlt)), hd.2⟩,
          mem_Ico.mpr ⟨Nat.pos_of_ne_zero (Ne.symm hd.1), Nat.mod_lt _ (by decide)⟩⟩)
        fun _ _ _ _ h => by have := congrArg Prod.fst h; have := congrArg Prod.snd h; dsimp at *; omega
    rw [card_erase_of_mem (by simp [Z]), card_product, Nat.card_Ico] at hmap
    simp only [pow_succ]; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a231817.main := by
  classical
  have hpow : Tendsto (fun N : ℕ => (9 / 10 : ℝ) ^ Nat.log 10 N) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp <|
      tendsto_atTop.2 fun k => by filter_upwards [eventually_ge_atTop (10 ^ k)] with N hN; exact Nat.le_log_of_pow_le (by decide) hN
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ (by simpa using hpow.const_mul 18)
  filter_upwards [eventually_ge_atTop 1] with N hN
  let k := Nat.log 10 N
  have hce : exceptions N ≤ 18 * 9 ^ k := by
    have hcard : exceptions N ≤ (Z (k + 1)).card := card_le_card fun n hn => by
      obtain ⟨hn, hex⟩ := mem_filter.mp hn
      obtain ⟨hnpos, hnle⟩ := mem_Icc.mp hn
      exact mem_filter.mpr ⟨mem_range.mpr (hnle.trans_lt (Nat.lt_pow_succ_log_self (by decide) N)),
        fun hd => hex ⟨0, Finset.prod_eq_zero (Nat.mem_divisors_self n (by omega)) (List.prod_eq_zero hd)⟩⟩
    have := cz (k + 1); rw [pow_succ] at this; omega
  have hnum : (exceptions N : ℝ) ≤ 18 * (9 : ℝ) ^ k := by exact_mod_cast hce
  have hden : (10 : ℝ) ^ k ≤ N := by exact_mod_cast Nat.pow_log_le_self 10 (by omega : N ≠ 0)
  calc (exceptions N : ℝ) / N ≤ (18 * (9 : ℝ) ^ k) / (10 : ℝ) ^ k :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 18 * (9 / 10 : ℝ) ^ k := by rw [div_pow]; ring
