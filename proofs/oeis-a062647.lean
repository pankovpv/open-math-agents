import OMAStatements.S_oeis_a062647
import Mathlib

open OMA.S_oeis_a062647

private lemma gsm : StrictMono gap := strictMono_nat_of_lt_succ fun n => by
  have h1 : 80 ^ n ≤ 81 ^ n := Nat.pow_le_pow_left (by norm_num) n
  have h2 : 0 < 80 ^ n := by positivity
  unfold gap; rw [pow_succ, pow_succ]
  generalize 81 ^ n = a at *; generalize 80 ^ n = b at *; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a062647.main := by
  intro k q hq hp hd
  have hqd : q = gap k := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd
  have hle (n : ℕ) : 80 ^ n ≤ 81 ^ n := Nat.pow_le_pow_left (by norm_num) n
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | hk
  · exfalso
    obtain rfl : k = 2 * m := by omega
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp [gap] at hq; exact Nat.not_prime_zero hq
    have hab := hle m
    have h1 : 0 < 80 ^ m := by positivity
    have h2 : 0 < 81 ^ m := by positivity
    have hfac : gap (2 * m) = (81 ^ m + 80 ^ m) * (81 ^ m - 80 ^ m) := by
      unfold gap; rw [pow_mul', pow_mul', sq, sq]; exact Nat.mul_self_sub_mul_self_eq _ _
    rcases (Nat.dvd_prime hq).mp ⟨_, hfac⟩ with h | h
    · omega
    · rw [hfac] at h
      have h3 : 81 ^ m - 80 ^ m = 1 := Nat.eq_of_mul_eq_mul_left (show 0 < 81 ^ m + 80 ^ m by omega) (by rw [mul_one]; exact h.symm)
      have h5 : m = 1 := gsm.injective (show gap m = gap 1 by simpa [gap] using h3)
      subst h5; norm_num [gap] at hq
  · have hk0 : 0 < k := hk.pos
    have : Fact q.Prime := ⟨hp⟩
    have hcast : (81 : ZMod q) ^ k = 80 ^ k := by
      have h1 : ((81 ^ k - 80 ^ k : ℕ) : ZMod q) = 0 := by change ((gap k : ℕ) : ZMod q) = 0; rw [← hqd]; exact ZMod.natCast_self q
      rw [Nat.cast_sub (hle k)] at h1; push_cast at h1; exact sub_eq_zero.mp h1
    have h80 : (80 : ZMod q) ≠ 0 := fun h => by
      rw [h, zero_pow hk0.ne'] at hcast
      have h' : (81 : ZMod q) - 80 = 1 := by norm_num
      rw [(pow_eq_zero_iff hk0.ne').mp hcast, h] at h'; simp at h'
    have hu : ((81 : ZMod q) / 80) ^ k = 1 := by rw [div_pow, hcast]; exact div_self (pow_ne_zero _ h80)
    have hu0 : (81 : ZMod q) / 80 ≠ 0 := fun h => by rw [h, zero_pow hk0.ne'] at hu; exact zero_ne_one hu
    have hdk : orderOf ((81 : ZMod q) / 80) = k := by
      by_contra hne
      have hdpos : 0 < orderOf ((81 : ZMod q) / 80) := (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk0, hu⟩).orderOf_pos
      have hlt : orderOf ((81 : ZMod q) / 80) < k := lt_of_le_of_ne (Nat.le_of_dvd hk0 (orderOf_dvd_of_pow_eq_one hu)) hne
      generalize hdd : orderOf ((81 : ZMod q) / 80) = d at *
      have hud : ((81 : ZMod q) / 80) ^ d = 1 := by rw [← hdd]; exact pow_orderOf_eq_one _
      rw [div_pow] at hud
      have h1 : ((gap d : ℕ) : ZMod q) = 0 := by
        unfold gap; rw [Nat.cast_sub (hle d)]; push_cast; exact sub_eq_zero.mpr ((div_eq_one_iff_eq (pow_ne_zero _ h80)).mp hud)
      have h3 : 0 < gap d := by have := gsm hdpos; rw [show gap 0 = 0 by simp [gap]] at this; exact this
      have h4 := Nat.le_of_dvd h3 ((ZMod.natCast_eq_zero_iff _ _).mp h1)
      have := gsm hlt; omega
    have hqodd : ¬ Even q := fun he => by
      rw [hqd, gap, Nat.even_sub (hle k), Nat.even_pow, Nat.even_pow] at he
      exact (by decide : ¬ Even 81) (he.mpr ⟨by decide, hk0.ne'⟩).1
    have h2d : 2 ∣ q - 1 := by
      rcases hp.eq_two_or_odd' with h | ⟨t, ht⟩
      · exact absurd (by rw [h]; decide) hqodd
      · exact ⟨t, by omega⟩
    obtain ⟨n, hn⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_comm.mp hk.coprime_two_right) h2d
      (hdk ▸ ZMod.orderOf_dvd_card_sub_one hu0)
    have := hp.two_le
    refine ⟨n, by rcases Nat.eq_zero_or_pos n with rfl | h0; omega; exact h0, by rw [show q = 2 * k * n + 1 by omega]; ring⟩
