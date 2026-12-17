import OMAStatements.S_oeis_a256480

-- Chai Wah Wu's conjecture. The original covering system and 96-digit
-- counterexample are from PR #9829. PR #25336 shortened the divisor proof,
-- and PR #156416 used one modulus. Here the period is doubled.
open OMA.S_oeis_a256480

private abbrev M : ℕ :=
  31204297354170630186243028314777777777777777777777777777777746573480423607147591534749463
private abbrev S : ℕ :=
  615715440462146872841218749110064373284133498133175871586427045455925914704490201504019
private def R := S * 10 ^ 393 % M
private def B (d k : ℕ) := Nat.ofDigits 10 (List.replicate k d)

set_option maxRecDepth 10000 in
private theorem per (d : ℕ) (hd : d < 10) : Function.Periodic (fun k => B d k % M) 480 := by
  have z : ∀ i < 10, B i 480 ≡ 0 [MOD M] := by decide +kernel
  intro k; change B d (k + 480) ≡ B d k [MOD M]
  simp only [B, List.replicate_add, Nat.ofDigits_append, List.length_replicate]
  simpa [B] using ((z d hd).mul_left (10 ^ k)).add_left (B d k)

set_option maxRecDepth 10000 in
private theorem cov : ∀ k < 480, ∀ d < 10, 0 < d →
    let g := (R + B d k).gcd M; 1 < g ∧ g ≤ 27097290271 := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a256480.main) := by
  intro h
  have len : (Nat.digits 10 S).length = 87 := by
    rw [Nat.length_digits 10 S (by decide) (by decide),
      Nat.log_eq_of_pow_le_of_lt_pow (m := 86) (by decide +kernel) (by decide +kernel)]
  have hs : S ≡ 10 ^ (Nat.digits 10 S).length * R [MOD M] := by rw [len]; decide +kernel
  apply h S (by decide) (by decide)
  intro d hd hd' k _ hp
  let b := 10 ^ (Nat.digits 10 S).length
  let x := R + B d (k % 480)
  have hf : prep S d k = S + b * B d k := by rw [prep, Nat.ofDigits_append, Nat.ofDigits_digits, B]
  have hb : B d k ≡ B d (k % 480) [MOD M] := ((per d (by omega)).map_mod_nat k).symm
  have hc : prep S d k ≡ b * x [MOD M] := by
    rw [hf, show b * x = b * R + b * B d (k % 480) by dsimp [x]; ring]
    exact hs.add (hb.mul_left b)
  have hg := cov (k % 480) (Nat.mod_lt _ (by decide)) d (by omega) hd
  have hS : 27097290271 < S := by decide
  have hdvd := (hc.dvd_iff (Nat.gcd_dvd_right x M)).mpr
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_left x M) b)
  rcases hp.eq_one_or_self_of_dvd _ hdvd with he | he <;> dsimp only [x] at he <;> omega
