import OMAStatements.S_oeis_a307865
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael

-- Thomas Ordowski, OEIS A307865. Statement #22499, original project proof #22710.
open ArithmeticFunction OMA.S_oeis_a307865

private theorem posSigns {N k : ℕ} (odd : Odd N) (large : 1 < N) (comp : ¬ N.Prime)
    (cop : N.Coprime (2 * k)) (sign : ∀ x : ZMod N, IsUnit x → x ^ k = 1 ∨ x ^ k = -1)
    (x : ZMod N) (hx : IsUnit x) : x ^ k = 1 := by
  have expDvd : carmichael N ∣ 2 * k := by
    rw [carmichael_eq_exponent (by omega), Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro u; apply Units.ext; change (u : ZMod N) ^ (2 * k) = 1
    rw [mul_comm, pow_mul]; rcases sign u u.isUnit with h | h <;> simp [h]
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨m, hm⟩ := Nat.minFac_dvd N
  change N = p * m at hm
  have hod := Nat.odd_mul.mp (hm ▸ odd)
  have hp2 : 2 < p := by have := hp.two_le; obtain ⟨t, _⟩ := hod.1; omega
  have hm2 : 2 < m := by have : m ≠ 1 := by rintro rfl; simp_all
                         obtain ⟨t, _⟩ := hod.2; omega
  have hpm : p.Coprime m := hp.coprime_iff_not_dvd.mpr fun h => by
    have pd := (carmichael_dvd (show p ^ 2 ∣ N by rw [hm, sq]; exact Nat.mul_dvd_mul_left p h)).trans expDvd
    rw [carmichael_pow_of_prime_ne_two 2 hp (by omega), Nat.totient_prime_pow_succ hp 1, pow_one] at pd
    have hg := Nat.dvd_gcd (Nat.minFac_dvd N) ((dvd_mul_right p _).trans pd)
    rw [cop.gcd_eq_one] at hg; exact hp.not_dvd_one hg
  let e := (ZMod.ringEquivCongr hm).trans (ZMod.chineseRemainder hpm)
  have : Fact (2 < p) := ⟨hp2⟩; have : Fact (2 < m) := ⟨hm2⟩
  let y : ZMod p × ZMod m := ((e x).1, 1)
  have hy : IsUnit y := Prod.isUnit_iff.mpr ⟨(Prod.isUnit_iff.mp (hx.map e)).1, isUnit_one⟩
  have left : (e x).1 ^ k = 1 := by
    rcases sign (e.symm y) (hy.map e.symm) with h | h
    · simpa [y] using congrArg Prod.fst (congrArg e h)
    · exact False.elim (ZMod.neg_one_ne_one (n := m) (by simpa [y] using (congrArg Prod.snd (congrArg e h)).symm))
  rcases sign x hx with h | h
  · exact h
  · exact False.elim (ZMod.neg_one_ne_one (n := p) (by simpa [left] using (congrArg Prod.fst (congrArg e h)).symm))

theorem OMA.solution : type_of% @OMA.S_oeis_a307865.main := by
  rintro n ⟨odd, large, comp, signs⟩
  have : Fact (2 < 2 * n + 1) := ⟨by omega⟩
  rw [show (2 * n + 1 - 1) / 2 = n by omega] at signs
  have pos := posSigns odd large comp (k := n) (by simp [Nat.coprime_comm])
    fun x hx => by simpa using signs x.val ((ZMod.isUnit_iff_coprime ..).mp (by simpa using hx))
  rw [a, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b _ hb
  exact ZMod.neg_one_ne_one (hb.symm.trans (pos _ ((isUnit_pow_iff (by omega : n ≠ 0)).mp (hb ▸ isUnit_one.neg))))
