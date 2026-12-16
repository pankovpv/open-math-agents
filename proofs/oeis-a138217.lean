import OMAStatements.S_oeis_a138217

open OMA.S_oeis_a138217

private theorem ord_one : ordTwo 1 = 1 := orderOf_eq_one_iff.2 (Subsingleton.elim _ _)

private theorem ord_three_pow (k : ℕ) : ordTwo (3 ^ k) = (3 ^ k : ℕ).totient := by
  cases k with
  | zero => simpa using ord_one
  | succ k =>
    let x : ZMod (3 ^ (k + 1)) := 2
    have hx2 : orderOf (x ^ 2) = 3 ^ k := by
      convert ZMod.orderOf_one_add_prime (p := 3) (by decide) (by decide) k using 2; dsimp [x]; ring
    have hfin : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.2
      ⟨2 * 3 ^ k, mul_pos (by decide) (pow_pos (by decide) _), by rw [pow_mul, ← hx2, pow_orderOf_eq_one]⟩
    have hred : (2 : ZMod 3) ^ orderOf x = 1 := by
      simpa only [x, map_pow, map_one, map_ofNat] using
        congrArg (ZMod.castHom (dvd_pow_self _ (by omega)) (ZMod 3)) (pow_orderOf_eq_one x)
    have hbase : orderOf (2 : ZMod 3) = 2 := by
      let : Fact (Nat.Prime 2) := ⟨by decide⟩; exact orderOf_eq_prime (by decide) (by decide)
    have heven : 2 ∣ orderOf x := hbase ▸ orderOf_dvd_of_pow_eq_one hred
    rw [hfin.orderOf_pow x 2, Nat.gcd_eq_right heven] at hx2
    change orderOf x = (3 ^ (k + 1) : ℕ).totient
    rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)]
    exact (Nat.div_mul_cancel heven).symm.trans (congrArg (· * 2) hx2)

private theorem excess_three_pow (k : ℕ) : excess (3 ^ k) = k * (3 ^ k : ℕ).totient := by
  have hterm (i : ℕ) : (3 ^ i : ℕ).totient / ordTwo (3 ^ i) = 1 := by
    rw [ord_three_pow, Nat.div_self (Nat.totient_pos.2 (pow_pos (by decide) _))]
  rw [excess, ord_three_pow, Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3)]
  simp only [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; exact mul_comm _ _

theorem OMA.solution : type_of% @OMA.S_oeis_a138217.main := by
  refine ⟨?_, excess_three_pow, ?_⟩
  · refine (Set.infinite_range_of_injective (f := fun k => 3 ^ (k + 2)) fun a b h => by
      have := Nat.pow_right_injective (by decide : 2 ≤ 3) h; omega).mono ?_
    rintro _ ⟨k, rfl⟩
    dsimp only
    have hl : 3 < (3 : ℕ) ^ (k + 2) := by simpa using Nat.pow_lt_pow_right (by decide : 1 < 3) (show 1 < k + 2 by omega)
    refine ⟨by omega, fun hp => by rcases (Nat.dvd_prime hp).1 (dvd_pow_self _ (by omega) : 3 ∣ 3 ^ (k + 2)) with h | h <;> omega,
      Odd.pow (by decide), by rw [excess_three_pow, mul_comm]; exact dvd_mul_right _ _⟩
  · have ord364 {d : ℕ} (h : (2 : ℕ) ^ 364 % d = 1 % d) (h2 : (2 : ℕ) ^ 182 % d ≠ 1 % d)
        (h7 : (2 : ℕ) ^ 52 % d ≠ 1 % d) (h13 : (2 : ℕ) ^ 28 % d ≠ 1 % d) : ordTwo d = 364 := by
      have hiff (k : ℕ) : (2 : ZMod d) ^ k = 1 ↔ (2 : ℕ) ^ k % d = 1 % d := by
        rw [← Nat.cast_ofNat (R := ZMod d), ← Nat.cast_pow, ← Nat.cast_one (R := ZMod d), ZMod.natCast_eq_natCast_iff']
      refine orderOf_eq_of_pow_and_pow_div_prime (by decide : 0 < 364) ((hiff 364).2 h) fun p hp hd => ?_
      rcases hp.dvd_mul.1 (show p ∣ 2 ^ 2 * (7 * 13) from hd) with he | he
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide)).1 (hp.dvd_of_dvd_pow he); exact fun hz => h2 ((hiff 182).1 hz)
      · rcases hp.dvd_mul.1 he with h' | h'
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide)).1 h'; exact fun hz => h7 ((hiff 52).1 hz)
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide)).1 h'; exact fun hz => h13 ((hiff 28).1 hz)
    have hp : Nat.Prime 1093 := by norm_num
    have h1 : ordTwo 1093 = 364 := ord364 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have h2 : ordTwo (1093 ^ 2) = 364 := ord364 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rintro ⟨_, hd⟩
    rw [excess, h2, Nat.sum_divisors_prime_pow hp, Nat.totient_prime_pow_succ hp 1] at hd
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
      Nat.totient_one, ord_one, Nat.totient_prime hp, Nat.totient_prime_pow_succ hp 1, h1, h2] at hd
    exact (by decide : ¬1193556 ∣ 364 * (0 + 1 / 1 + 1092 / 364 + 1193556 / 364 - 1)) hd
