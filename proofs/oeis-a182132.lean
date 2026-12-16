import OMAStatements.S_oeis_a182132

open OMA.S_oeis_a182132

private lemma fp {N p b : ℕ} (hp : p.Prime) (hpN : p ∣ N) (hd : p - 1 ∣ N - 1) (hb : b.Coprime N) :
    b ^ (N - 1) ≡ 1 [MOD p] := by
  obtain ⟨t, ht⟩ := hd
  have h := Nat.ModEq.pow_totient (hb.coprime_dvd_right hpN)
  rw [Nat.totient_prime hp] at h; rw [ht, pow_mul]; simpa using h.pow t

private lemma mod_mul {x p q : ℕ} (hpq : p.Coprime q) (hp : x ≡ 1 [MOD p]) (hq : x ≡ 1 [MOD q]) :
    x ≡ 1 [MOD p * q] := (Nat.modEq_and_modEq_iff_modEq_mul hpq).1 ⟨hp, hq⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a182132.main := by
  refine ⟨fun n hn h1 h2 h3 => ?_, ⟨1, le_rfl, ?_, by norm_num⟩⟩
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have e1 : 30 * (j + 1) - 7 = 30 * j + 23 := by omega
    have e2 : 90 * (j + 1) - 23 = 90 * j + 67 := by omega
    have e3 : 300 * (j + 1) - 79 = 300 * j + 221 := by omega
    rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; unfold C; rw [e1, e2, e3]
    set p := 30 * j + 23; set q := 90 * j + 67; set r := 300 * j + 221
    have key : p * q * r - 1 = 60 * (15 * j + 11) * (900 * j ^ 2 + 1363 * j + 516) := by
      have : p * q * r = 60 * (15 * j + 11) * (900 * j ^ 2 + 1363 * j + 516) + 1 := by ring
      omega
    have dp : p - 1 ∣ p * q * r - 1 := by rw [key, show p - 1 = 2 * (15 * j + 11) by omega]; exact ⟨30 * (900 * j ^ 2 + 1363 * j + 516), by ring⟩
    have dq : q - 1 ∣ p * q * r - 1 := by rw [key, show q - 1 = 6 * (15 * j + 11) by omega]; exact ⟨10 * (900 * j ^ 2 + 1363 * j + 516), by ring⟩
    have dr : r - 1 ∣ p * q * r - 1 := by rw [key, show r - 1 = 20 * (15 * j + 11) by omega]; exact ⟨3 * (900 * j ^ 2 + 1363 * j + 516), by ring⟩
    have hpq := (Nat.coprime_primes h1 h2).2 (by omega)
    have hpr := (Nat.coprime_primes h1 h3).2 (by omega)
    have hqr := (Nat.coprime_primes h2 h3).2 (by omega)
    have := h1.two_le; have := h2.two_le; have := h3.two_le
    have h1pq : 1 < p * q := by nlinarith
    refine ⟨by nlinarith, Nat.not_prime_mul (by omega) (by omega), fun b hb => ?_⟩
    exact mod_mul (hpr.mul_left hqr) (mod_mul hpq (fp h1 ⟨q * r, by ring⟩ dp hb) (fp h2 ⟨p * r, by ring⟩ dq hb)) (fp h3 (dvd_mul_left _ _) dr hb)
  · rw [show C 1 = 13 * 17 * 23 * 67 by norm_num [C]]
    refine ⟨by norm_num, Nat.not_prime_mul (by norm_num) (by norm_num), fun b hb => ?_⟩
    have f1 := fp (by norm_num : Nat.Prime 13) (by norm_num) (by norm_num) hb
    have f2 := fp (by norm_num : Nat.Prime 17) (by norm_num) (by norm_num) hb
    have f3 := fp (by norm_num : Nat.Prime 23) (by norm_num) (by norm_num) hb
    have f4 := fp (by norm_num : Nat.Prime 67) (by norm_num) (by norm_num) hb
    exact mod_mul (by decide) (mod_mul (by decide) (mod_mul (by decide) f1 f2) f3) f4
