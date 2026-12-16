import OMAStatements.S_oeis_a240239
import Mathlib

private lemma dfp (q : ℕ) (hq : q.Prime) (h5 : q % 5 = 4) : q ∣ Nat.fib (q - 1) := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hsq : IsSquare ((q : ℕ) : ZMod 5) := by
    rw [(ZMod.natCast_eq_natCast_iff' q 4 5).2 (by omega)]; exact ⟨2, by norm_num⟩
  obtain ⟨s, hs⟩ := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := q) (by norm_num) (by omega)).1 hsq
  have hs' : (5 : ZMod q) = s * s := by simpa using hs
  have bin (n : ℕ) : s * 2 ^ n * (Nat.fib n : ZMod q) = (1 + s) ^ n - (1 - s) ^ n ∧
      s * 2 ^ (n + 1) * (Nat.fib (n + 1) : ZMod q) = (1 + s) ^ (n + 1) - (1 - s) ^ (n + 1) := by
    induction n with
    | zero => simp; ring
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [Nat.fib_add_two, show (1 + s) ^ (n + 1 + 1) = 2 * (1 + s) ^ (n + 1) + 4 * (1 + s) ^ n by linear_combination -(1 + s) ^ n * hs',
        show (1 - s) ^ (n + 1 + 1) = 2 * (1 - s) ^ (n + 1) + 4 * (1 - s) ^ n by linear_combination -(1 - s) ^ n * hs']
      push_cast; linear_combination 4 * ih.1 + 2 * ih.2
  have hb := (bin (q - 1)).1
  have h2 : (2 : ZMod q) ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using h)); have := hq.two_le; omega
  have h4 : (4 : ZMod q) ≠ 0 := by simpa [show (4 : ZMod q) = 2 * 2 by norm_num] using mul_ne_zero h2 h2
  have hAB : (1 + s) * (1 - s) = -4 := by linear_combination hs'
  have hA : (1 + s) ≠ 0 := fun h => h4 (by rw [h, zero_mul] at hAB; linear_combination hAB)
  have hB : (1 - s) ≠ 0 := fun h => h4 (by rw [h, mul_zero] at hAB; linear_combination hAB)
  rw [ZMod.pow_card_sub_one_eq_one hA, ZMod.pow_card_sub_one_eq_one hB, sub_self] at hb
  have hs0 : s ≠ 0 := fun h => by
    rw [h, mul_zero] at hs'
    have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).1 ((ZMod.natCast_eq_zero_iff _ _).1 (by simpa using hs'))
    omega
  refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
  rcases mul_eq_zero.1 hb with h | h
  · exact (mul_eq_zero.1 h).elim (absurd · hs0) (absurd · (pow_ne_zero _ h2))
  · exact h

theorem OMA.solution : type_of% @OMA.S_oeis_a240239.main := by
  rintro q p k ⟨hp, -, hq, hdvd⟩ hform hk
  have hp2 : p ≠ 2 := by rintro rfl; have := Nat.le_of_dvd one_pos hdvd; have := hq.two_le; omega
  obtain ⟨a, ha⟩ : ∃ a, p = 2 * a + 1 := ⟨p / 2, by have := hp.eq_two_or_odd; omega⟩
  have : Fact q.Prime := ⟨hq⟩
  have := hp.two_le; have := hq.two_le
  rcases hform with hp' | hm'
  · have hq4 : q % 4 = 3 := by
      obtain ⟨j, hj⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
      rw [hp', hj, ha, show 2 * (2 * j + 1) * (2 * a + 1) + 1 = 4 * (2 * j * a + j + a) + 3 by ring]; omega
    have hsum : (Nat.fib (a + 1) : ZMod q) ^ 2 = -(Nat.fib a : ZMod q) ^ 2 := by
      have h0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
      rw [ha, Nat.fib_two_mul_add_one] at h0; push_cast at h0; linear_combination h0
    refine ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (fun h => ?_) hsum hq4
    rw [h] at hsum
    have hg := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).1 h)
      ((ZMod.natCast_eq_zero_iff _ _).1 (by simpa using hsum : (Nat.fib (a + 1) : ZMod q) = 0))
    rw [Nat.fib_coprime_fib_succ a] at hg
    have := Nat.le_of_dvd one_pos hg; omega
  · have hq5 : q % 5 = 4 := by
      obtain ⟨j, hj⟩ : ∃ j, k = 10 * j + 5 := ⟨k / 10, by omega⟩
      rw [hm', hj, show 2 * (10 * j + 5) * p = 5 * (4 * j * p + 2 * p) by ring]; omega
    have hg : Nat.gcd p (q - 1) = 1 := (Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => by
      have := Nat.le_of_dvd (by norm_num : 0 < 2) ((Nat.dvd_add_right hd).1 (by rw [show q - 1 + 2 = 2 * k * p by omega]; exact dvd_mul_left p _))
      omega
    have hfg : q ∣ Nat.fib (Nat.gcd p (q - 1)) := Nat.fib_gcd p (q - 1) ▸ Nat.dvd_gcd hdvd (dfp q hq hq5)
    rw [hg] at hfg
    have := Nat.le_of_dvd one_pos hfg; omega
