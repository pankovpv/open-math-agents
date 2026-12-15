import OMAStatements.S_oeis_a291271

-- Problem: A291271: The arithmetic function v_4(n,2).
-- Upstream: formal-conjectures statements/oeis-a291271.lean:0 (declaration OMA.S_oeis_a291271.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: d - gcd(d,4) is always even, so floor((d-1-gcd(d,4))/2) + 1 = (d - gcd(d,4))/2 and
-- the value at a divisor d of n is (d - gcd(d,4))/2 * n/d. For n = d*m one has
-- gcd(dm,4) | gcd(dm,4m) = gcd(d,4)*m, hence d*gcd(n,4) <= gcd(d,4)*n, which says that the value at
-- d is at most the value (n - gcd(n,4))/2 at d = n. So v_4(n,2) = (n - gcd(n,4))/2. Finally
-- cos(n*Pi) + cos(n*Pi/2) = gcd(n,4) - 2, by the residue of n modulo 4.

open OMA.S_oeis_a291271 in
theorem OMA.solution : type_of% @OMA.S_oeis_a291271.main := by
  intro n hn
  have hfl (d : ℕ) : ((⌊((d : ℝ) - 1 - (Nat.gcd d 4 : ℝ)) / ((2 : ℕ) : ℝ)⌋ + 1 : ℤ) : ℝ) =
      ((d : ℝ) - (Nat.gcd d 4 : ℝ)) / 2 := by
    have hg : Nat.gcd d 4 = Nat.gcd (d % 4) 4 := by rw [Nat.gcd_comm, Nat.gcd_rec]
    have hev : ∃ t : ℤ, (d : ℤ) - (Nat.gcd d 4 : ℤ) = 2 * t := by
      have : d % 4 < 4 := Nat.mod_lt d (by decide)
      interval_cases h : d % 4 <;> norm_num at hg <;> exact ⟨((d : ℤ) - (Nat.gcd d 4 : ℤ)) / 2, by omega⟩
    obtain ⟨t, ht⟩ := hev
    have htR : (d : ℝ) - (Nat.gcd d 4 : ℝ) = 2 * t := by exact_mod_cast ht
    have h0 : ⌊((d : ℝ) - 1 - (Nat.gcd d 4 : ℝ)) / ((2 : ℕ) : ℝ)⌋ = t - 1 := by
      rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
    rw [h0]; push_cast; linarith
  have hv : a n = ((n : ℝ) - (Nat.gcd n 4 : ℝ)) / 2 := IsGreatest.csSup_eq ⟨
    ⟨n, Nat.mem_divisors_self n (by omega), by
      rw [hfl, mul_div_assoc, div_self (by exact_mod_cast (by omega : n ≠ 0)), mul_one]⟩,
    fun x ⟨d, hd, hx⟩ => by
      rw [hx, hfl]
      obtain ⟨⟨m, rfl⟩, hn0⟩ := Nat.mem_divisors.mp hd
      have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => hn0 (by simp [h])
      have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => hn0 (by simp [h])
      have hc : Nat.gcd (d * m) 4 ≤ Nat.gcd d 4 * m := Nat.le_of_dvd
        (Nat.mul_pos (Nat.gcd_pos_of_pos_right d (by decide)) hm0)
        (Nat.gcd_mul_right d m 4 ▸ Nat.gcd_dvd_gcd_of_dvd_right (d * m) (Nat.dvd_mul_right 4 m))
      have hcR : (Nat.gcd (d * m) 4 : ℝ) ≤ (Nat.gcd d 4 : ℝ) * m := by exact_mod_cast hc
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
      rw [div_le_iff₀ hdR]; push_cast; nlinarith [mul_le_mul_of_nonneg_left hcR hdR.le]⟩
  have hcos : Real.cos (n * Real.pi) + Real.cos (n * Real.pi / 2) = (Nat.gcd n 4 : ℝ) - 2 := by
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
      ⟨n / 4, n % 4, Nat.mod_lt n (by decide), (Nat.div_add_mod n 4).symm⟩
    have hg : Nat.gcd (4 * q + r) 4 = Nat.gcd r 4 := by
      rw [Nat.gcd_comm, Nat.gcd_rec, show (4 * q + r) % 4 = r by omega]
    rw [Real.cos_nat_mul_pi, show ((4 * q + r : ℕ) : ℝ) * Real.pi / 2 = r * Real.pi / 2 + q * (2 * Real.pi) by
        push_cast; ring, Real.cos_add_nat_mul_two_pi, hg, pow_add, pow_mul]
    interval_cases r
    · norm_num
    · norm_num [Real.cos_pi_div_two]
    · rw [show ((2 : ℕ) : ℝ) * Real.pi / 2 = Real.pi by push_cast; ring, Real.cos_pi]; norm_num
    · rw [show ((3 : ℕ) : ℝ) * Real.pi / 2 = Real.pi / 2 + Real.pi by push_cast; ring,
        Real.cos_add_pi, Real.cos_pi_div_two]; norm_num
  linarith
