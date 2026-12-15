import OMAStatements.S_oeis_a369897

open OMA.S_oeis_a369897

theorem OMA.solution : type_of% @OMA.S_oeis_a369897.main := by
  intro a b ha hb hab he dickson
  have ha0 : a ≠ 0 := ha.1; have hb0 : b ≠ 0 := hb.1
  let u : ℤ := -a.gcdA b
  let v : ℤ := a.gcdB b
  have hbez : (b : ℤ) * v = (a : ℤ) * u + 1 := by
    have h := Nat.gcd_eq_gcd_ab a b; rw [hab.gcd_eq_one, Nat.cast_one] at h; dsimp [u, v]; linear_combination -h
  have hAdm (p : ℕ) (hp : p.Prime) : ∃ t : ℤ, ∀ i : Fin 2, ¬ (p : ℤ) ∣ (![b, a] i : ℤ) * t + ![u, v] i := by
    let : Fact p.Prime := ⟨hp⟩
    have hmod : (b : ZMod p) * (v : ZMod p) = (a : ZMod p) * (u : ZMod p) + 1 := by
      simpa only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one] using congrArg (Int.cast (R := ZMod p)) hbez
    have hrel (t : ZMod p) : (b : ZMod p) * ((a : ZMod p) * t + v) = (a : ZMod p) * ((b : ZMod p) * t + u) + 1 := by
      linear_combination hmod
    have hloc : ∃ t : ZMod p, (b : ZMod p) * t + u ≠ 0 ∧ (a : ZMod p) * t + v ≠ 0 := by
      by_cases ha' : (a : ZMod p) = 0
      · have hb' : (b : ZMod p) ≠ 0 := fun hb' => by simp [ha', hb'] at hmod
        refine ⟨(1 - u) / b, ?_, fun hz => zero_ne_one <| by have := hrel ((1 - u) / b); rwa [hz, ha', mul_zero, zero_mul, zero_add] at this⟩
        rw [mul_comm (b : ZMod p), div_mul_cancel₀ _ hb', sub_add_cancel]; exact one_ne_zero
      by_cases hb' : (b : ZMod p) = 0
      · refine ⟨(1 - v) / a, fun hz => zero_ne_one <| by have := hrel ((1 - v) / a); rwa [hz, hb', zero_mul, mul_zero, zero_add] at this, ?_⟩
        rw [mul_comm (a : ZMod p), div_mul_cancel₀ _ ha', sub_add_cancel]; exact one_ne_zero
      have h2 : (2 : ZMod p) ≠ 0 := by
        intro hz
        have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using hz))
        subst p
        rcases he with h | h
        · exact ha' ((ZMod.natCast_eq_zero_iff a 2).2 (even_iff_two_dvd.1 h))
        · exact hb' ((ZMod.natCast_eq_zero_iff b 2).2 (even_iff_two_dvd.1 h))
      have ht : (b : ZMod p) * (((a : ZMod p)⁻¹ - u) / b) + u = (a : ZMod p)⁻¹ := by
        rw [mul_comm (b : ZMod p), div_mul_cancel₀ _ hb', sub_add_cancel]
      refine ⟨((a : ZMod p)⁻¹ - u) / b, ht.trans_ne (inv_ne_zero ha'), fun hz => h2 ?_⟩
      have hr := hrel (((a : ZMod p)⁻¹ - u) / b)
      rw [hz, mul_zero, ht, mul_inv_cancel₀ ha', one_add_one_eq_two] at hr; exact hr.symm
    obtain ⟨t, ht0, ht1⟩ := hloc
    refine ⟨t.val, fun i => ?_⟩
    fin_cases i <;> rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] <;>
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_mul, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hInf := dickson 2 (by decide) ![b, a] ![u, v] (fun i => by fin_cases i <;> exact Nat.pos_of_ne_zero ‹_›) hAdm
  have htoNat {x : ℤ} (h : x.toNat.Prime) : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by have := h.pos; omega)
  refine Set.infinite_of_injOn_mapsTo (f := fun n : ℕ => a * ((b : ℤ) * n + u).toNat) ?_ ?_ hInf
  · intro m hm n hn hmn
    have hx := congrArg (Nat.cast (R := ℤ)) (mul_left_cancel₀ ha0 hmn)
    have hpm : ((b : ℤ) * m + u).toNat.Prime := hm.2 0
    have hpn : ((b : ℤ) * n + u).toNat.Prime := hn.2 0
    rw [htoNat hpm, htoNat hpn] at hx
    exact_mod_cast mul_left_cancel₀ (show (b : ℤ) ≠ 0 by exact_mod_cast hb0) (add_right_cancel hx)
  · intro n hn
    let p := ((b : ℤ) * n + u).toNat; let q := ((a : ℤ) * n + v).toNat
    have hp : p.Prime := hn.2 0; have hq : q.Prime := hn.2 1
    have hNext : a * p + 1 = b * q := by
      exact_mod_cast (show (a : ℤ) * p + 1 = b * q by rw [htoNat hp, htoNat hq]; linear_combination -hbez)
    exact ⟨⟨Nat.IsAlmostPrime.mul ha hp.isAlmostPrime_one, hNext ▸ Nat.IsAlmostPrime.mul hb hq.isAlmostPrime_one⟩,
      p, q, hp, hq, rfl, hNext⟩
