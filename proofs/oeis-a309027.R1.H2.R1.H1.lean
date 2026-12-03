import OMAReductions.R_oeis_a309027_R1_H2_R1

-- Step oeis-a309027.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a309027.R1.H2.R1
-- Credit: @pankovpv

private lemma prod_mod_eight_one_or_three :
    ∀ l : List ℕ, (∀ p ∈ l, p % 8 = 1 ∨ p % 8 = 3) →
      l.prod % 8 = 1 ∨ l.prod % 8 = 3
  | [], _ => Or.inl (by decide)
  | p :: l, hl => by
    have hp := hl p List.mem_cons_self
    have hrest := prod_mod_eight_one_or_three l (fun q hq => hl q (List.mem_cons_of_mem p hq))
    rw [List.prod_cons, Nat.mul_mod]
    rcases hp with hp | hp <;> rcases hrest with hr | hr <;> simp [hp, hr]

theorem OMA.solution : OMA.R_oeis_a309027_R1_H2_R1.H1 := by
  intro X Y hEq
  by_contra hnotEven
  have hYodd : Y % 2 = 1 := by
    rcases Int.even_or_odd Y with hE | ⟨k, hk⟩
    · exact absurd hE hnotEven
    · omega
  have hY2mod8 : Y ^ 2 % 8 = 1 := by
    have : Y % 8 = 1 ∨ Y % 8 = 3 ∨ Y % 8 = 5 ∨ Y % 8 = 7 := by omega
    rcases this with h | h | h | h <;>
      · rw [sq, Int.mul_emod, h]; decide
  have hX3mod8 : X ^ 3 % 8 = 1 := by
    have h1 : X ^ 3 = Y ^ 2 + 72 := by linarith
    rw [h1, Int.add_emod, hY2mod8]
    decide
  have hXmod8 : X % 8 = 1 := by
    have h0 : 0 ≤ X % 8 ∧ X % 8 < 8 := ⟨Int.emod_nonneg X (by decide), Int.emod_lt_of_pos X (by decide)⟩
    have hpow : (X % 8) ^ 3 % 8 = 1 := by
      have : (X % 8) ^ 3 % 8 = X ^ 3 % 8 := by simp [pow_three, Int.mul_emod]
      omega
    have hcases : X % 8 = 0 ∨ X % 8 = 1 ∨ X % 8 = 2 ∨ X % 8 = 3 ∨
        X % 8 = 4 ∨ X % 8 = 5 ∨ X % 8 = 6 ∨ X % 8 = 7 := by omega
    rcases hcases with h | h | h | h | h | h | h | h <;>
      simp [h] at hpow ⊢
  have hfac : (X - 4) * (X ^ 2 + 4 * X + 16) = Y ^ 2 + 8 := by linarith
  have hquad_pos : 0 < X ^ 2 + 4 * X + 16 := by nlinarith
  have hY8_pos : 0 < Y ^ 2 + 8 := by positivity
  have hXm4_pos : 0 < X - 4 := by nlinarith
  let n : ℕ := (X - 4).toNat
  have hn_cast : (n : ℤ) = X - 4 := Int.toNat_of_nonneg (by omega)
  have hn_ne : n ≠ 0 := by omega
  have hn_mod8 : n % 8 = 5 := by omega
  have hpf : ∀ p ∈ n.primeFactorsList, p % 8 = 1 ∨ p % 8 = 3 := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactorsList hp_mem
    have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactorsList hp_mem
    have hp2 : p ≠ 2 := by
      intro h2
      subst h2
      obtain ⟨k, hk⟩ := hpdvd
      omega
    have hp_dvd_int : (p : ℤ) ∣ Y ^ 2 + 8 := by
      have h1 : (p : ℤ) ∣ (n : ℤ) := Int.ofNat_dvd.mpr hpdvd
      rw [hn_cast] at h1
      exact dvd_trans h1 ⟨X ^ 2 + 4 * X + 16, hfac.symm⟩
    have : Fact p.Prime := ⟨hp⟩
    have hsq : IsSquare (-2 : ZMod p) := by
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h2z
        have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2z)
        have hle := Nat.le_of_dvd (by decide) this
        have := hp.two_le
        omega
      have hz : ((Y ^ 2 + 8 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp_dvd_int
      push_cast at hz
      refine ⟨(Y : ZMod p) * (2 : ZMod p)⁻¹, ?_⟩
      have hmul : ((Y : ZMod p) * (2 : ZMod p)⁻¹) * ((Y : ZMod p) * (2 : ZMod p)⁻¹) =
          (Y : ZMod p) ^ 2 * ((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹) := by ring
      rw [hmul]
      have hY2 : (Y : ZMod p) ^ 2 = -8 := eq_neg_of_add_eq_zero_left hz
      rw [hY2]
      have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
      calc
        (-2 : ZMod p) = -2 * 1 * 1 := by ring
        _ = -2 * ((2 : ZMod p) * (2 : ZMod p)⁻¹) * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by
          rw [h2inv]
        _ = -8 * ((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹) := by ring
    exact (ZMod.exists_sq_eq_neg_two_iff hp2).mp hsq
  have hprod := prod_mod_eight_one_or_three n.primeFactorsList hpf
  rw [Nat.prod_primeFactorsList hn_ne] at hprod
  omega
