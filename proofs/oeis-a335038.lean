import OMAStatements.S_oeis_a335038

open OMA.S_oeis_a335038 Finset

private def R (k : ℕ) : ℕ := Nat.ofDigits 10 (List.replicate k 1)

private theorem Rf (k : ℕ) : 9 * R k + 1 = 10 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [R, List.replicate_succ, Nat.ofDigits_cons, pow_succ, ← ih]; change 9 * (1 + 10 * R k) + 1 = _; ring

private theorem Rinj : Function.Injective R := fun a b h =>
  pow_right_injective₀ (by decide : 0 < (10 : ℕ)) (by decide) (by change (10 : ℕ) ^ a = 10 ^ b; rw [← Rf, ← Rf, h])

private theorem Rdvd (a b : ℕ) : R a ∣ R b ↔ a ∣ b := by
  have hf (k : ℕ) : 10 ^ k - 1 = 9 * R k := by rw [← Rf]; omega
  have hg := Nat.pow_sub_one_gcd_pow_sub_one 10 a b; rw [hf, hf, hf, Nat.gcd_mul_left] at hg
  rw [← Nat.gcd_eq_left_iff_dvd, ← Nat.gcd_eq_left_iff_dvd, show (R a).gcd (R b) = R (a.gcd b) by omega]
  exact Rinj.eq_iff

private theorem Rpos {k : ℕ} (hk : 0 < k) : 0 < R k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [R, List.replicate_succ, Nat.ofDigits_cons]; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a335038.main := by
  classical
  have Rcop (k : ℕ) : Nat.Coprime (R (2 ^ k)) 210 := by
    have h (j : ℕ) : 10 ^ (2 ^ j) % 1890 = 10 ∨ 10 ^ (2 ^ j) % 1890 = 100 ∨ 10 ^ (2 ^ j) % 1890 = 550 := by
      induction j with
      | zero => decide
      | succ j ih => rw [pow_succ, pow_mul, pow_two, Nat.mul_mod]; rcases ih with h | h | h <;> rw [h] <;> decide
    have hf := Rf (2 ^ k)
    have hm : R (2 ^ k) % 210 = 1 ∨ R (2 ^ k) % 210 = 11 ∨ R (2 ^ k) % 210 = 61 := by rcases h k with h | h | h <;> omega
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]; rcases hm with h | h | h <;> rw [h] <;> decide
  have tauR (k : ℕ) : tauZuck (R (2 ^ k)) = k + 1 := by
    let e : ℕ ↪ ℕ := ⟨fun j => R (2 ^ j), fun _ _ h => pow_right_injective₀ (by decide : 0 < (2 : ℕ)) (by decide) (Rinj h)⟩
    have hset : (Icc 1 (R (2 ^ k))).filter (fun d => R (2 ^ k) % d = 0 ∧ zuckerman d) = (range (k + 1)).map e := by
      ext d; simp only [mem_filter, mem_Icc, mem_map, mem_range]
      constructor
      · rintro ⟨_, hd, hz⟩
        have hdvd := Nat.dvd_of_mod_eq_zero hd
        have he : d = R (Nat.digits 10 d).length := by
          have hall (x : ℕ) (hx : x ∈ Nat.digits 10 d) : x = 1 := by
            have := Nat.digits_lt_base (by decide : 1 < 10) hx
            have hxd : x ∣ digitProduct d := List.dvd_prod hx
            have hxc := (Rcop k).coprime_dvd_left (hxd.trans ((Nat.dvd_of_mod_eq_zero hz.2).trans hdvd))
            have hx0 : x ≠ 0 := fun h => hz.1.ne' (by simpa [h] using hxd)
            interval_cases x <;> first | rfl | contradiction
          rw [R, ← List.eq_replicate_of_mem hall, Nat.ofDigits_digits]
        obtain ⟨j, hj, heq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ((Rdvd _ _).mp (he ▸ hdvd))
        exact ⟨j, by omega, by change R (2 ^ j) = d; rw [← heq, ← he]⟩
      · rintro ⟨j, hj, rfl⟩
        change (1 ≤ R (2 ^ j) ∧ R (2 ^ j) ≤ R (2 ^ k)) ∧ R (2 ^ k) % R (2 ^ j) = 0 ∧ zuckerman (R (2 ^ j))
        have hd := (Rdvd _ _).mpr (pow_dvd_pow 2 (by omega : j ≤ k))
        have hdig : Nat.digits 10 (R (2 ^ j)) = List.replicate (2 ^ j) 1 :=
          Nat.digits_ofDigits 10 (by decide) (List.replicate (2 ^ j) 1) (fun d hd => by have := (List.mem_replicate.mp hd).2; omega) (by simp)
        exact ⟨⟨Rpos (by positivity), Nat.le_of_dvd (Rpos (by positivity)) hd⟩, Nat.mod_eq_zero_of_dvd hd,
          by simp [zuckerman, digitProduct, hdig, List.prod_replicate, Nat.mod_one]⟩
    unfold tauZuck; rw [hset, card_map, card_range]
  intro n hn
  have h : ∃ m, tauZuck m = n := ⟨R (2 ^ (n - 1)), (tauR (n - 1)).trans (by omega)⟩
  unfold a335038; rw [dif_pos h]; intro hz
  have hs := Nat.find_spec h; rw [hz] at hs; simp [tauZuck] at hs; omega
