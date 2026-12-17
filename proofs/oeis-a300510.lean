import OMAStatements.S_oeis_a300510

-- Zhi-Wei Sun's conjecture, statement #32699. Joey Lu supplied the witness; original Lean disproof #50789.
open OMA.S_oeis_a300510

private def W : ℕ := 80397893435
private def M : ℕ :=
  603279079807454139691169685454347660130640261107815069185776353342154702906949905500145807906675178759371594906041648402639291792592554167129401264563813387401460018378911991968397863363813220132864270503133733259925820549

private lemma imp (sec : Bool) (k x y : ℕ) (h : 4 ^ k * (if sec then 5 else 2) + x ^ 2 + y ^ 2 = W ^ 2) : False := by
  have hk : k < 36 := by
    by_contra! hl
    have := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 4) hl) (show 2 ≤ if sec then 5 else 2 by cases sec <;> decide)
    have : W ^ 2 < 4 ^ 36 * 2 := by decide
    omega
  have cert : ∀ (s : Bool) (k : Fin 36),
      let r := W ^ 2 - 4 ^ k.val * (if s then 5 else 2)
      let d := r.gcd M; let e := r / d
      d * e = r ∧ d.Coprime e ∧ d % 4 = 3 ∧ e ≠ 0 := by decide +kernel
  have row := cert sec ⟨k, hk⟩
  dsimp only at row
  rw [show W ^ 2 - 4 ^ k * (if sec then 5 else 2) = x ^ 2 + y ^ 2 by omega] at row
  obtain ⟨hde, hc, hm, he⟩ := row
  have hd : (x ^ 2 + y ^ 2).gcd M ≠ 0 := by omega
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, (x ^ 2 + y ^ 2).gcd M = a ^ 2 + b ^ 2 := by
    refine Nat.eq_sq_add_sq_iff.mpr fun p hp h4 => ?_
    have pr := Nat.prime_of_mem_primeFactors hp; have dv := Nat.dvd_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨pr⟩
    have hv := Nat.eq_sq_add_sq_iff.mp ⟨x, y, hde⟩ p (Nat.mem_primeFactors.mpr ⟨pr, dvd_mul_of_dvd_left dv _, mul_ne_zero hd he⟩) h4
    rwa [padicValNat.mul hd he, padicValNat.eq_zero_of_not_dvd (pr.coprime_iff_not_dvd.mp (hc.coprime_dvd_left dv)), add_zero] at hv
  exact (by decide : ∀ i j : Fin 4, (i.val ^ 2 + j.val ^ 2) % 4 ≠ 3) ⟨a % 4, by omega⟩ ⟨b % 4, by omega⟩
    (Eq.trans (((Nat.mod_modEq a 4).pow 2).add ((Nat.mod_modEq b 4).pow 2)) (hab ▸ hm))

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a300510.main) := fun claim => by
  obtain ⟨⟨m, k, x, y⟩, hm, _, h⟩ := Set.nonempty_of_ncard_ne_zero ((claim W (by decide)).1 (by decide : 1 < W)).ne'
  rcases hm with rfl | rfl
  · exact imp false k x y h
  · exact imp true k x y h
