import OMAStatements.S_oeis_a175764

open OMA.S_oeis_a175764

theorem OMA.solution : type_of% @OMA.S_oeis_a175764.main := by
  have feq (k : ℕ) : f k = (k ^ 2 + 4).minFac := by
    have h2 : 2 ≤ k ^ 2 + 4 := by have := Nat.zero_le (k ^ 2); omega
    have nl : nextLargest (k ^ 2 + 4) = (k ^ 2 + 4) / (k ^ 2 + 4).minFac := le_antisymm
      (Finset.sup_le fun e he => by
        obtain ⟨⟨c, hc⟩, hlt⟩ := Nat.mem_properDivisors.mp he
        have hc2 : 2 ≤ c := by by_contra! h; interval_cases c <;> simp at hc <;> omega
        rw [show e = (k ^ 2 + 4) / c by rw [hc, Nat.mul_div_cancel _ (by omega)]]
        exact Nat.div_le_div_left (Nat.minFac_le_of_dvd hc2 ⟨e, by rw [hc]; ring⟩) (Nat.minFac_pos _))
      (Finset.le_sup (f := id) (Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.minFac_dvd _),
        Nat.div_lt_self (by omega) (Nat.minFac_prime (by omega)).one_lt⟩))
    unfold f; rw [nl]; exact Nat.div_div_self (Nat.minFac_dvd _) (by omega)
  have sq4 (k r : ℕ) : (k ^ 2 + 4) % r = ((k % r) ^ 2 + 4) % r := (((Nat.mod_modEq k r).pow 2).add_right 4).symm
  have mfeq {m q : ℕ} (hq : q.Prime) (hqm : q ∣ m) (hlow : ∀ r, r.Prime → r < q → ¬ r ∣ m) : m.minFac = q := by
    by_contra hne
    exact hlow m.minFac (Nat.minFac_prime fun h => hq.one_lt.ne' (Nat.dvd_one.mp (h ▸ hqm)))
      (lt_of_le_of_ne (Nat.minFac_le_of_dvd hq.two_le hqm) hne) (Nat.minFac_dvd m)
  have notp {k r : ℕ} (hr : 0 < r) (h : ∀ s < r, (s ^ 2 + 4) % r = 0 → k % r ≠ s) : ¬ r ∣ k ^ 2 + 4 :=
    fun d => h _ (Nat.mod_lt k hr) (by rw [← sq4]; exact Nat.mod_eq_zero_of_dvd d) rfl
  refine ⟨fun n hn hc => ⟨?_, fun t ht => Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp [Target] at ht; omega)⟩, fun n hc => ?_⟩
  · show Target (f n); rw [feq]
    by_cases he : n % 2 = 0
    · exact Or.inl (mfeq Nat.prime_two (Nat.dvd_of_mod_eq_zero (by simp [sq4, he])) fun r hr h2 => by interval_cases r <;> norm_num at hr)
    · refine Or.inr (Or.inl (mfeq (by norm_num) (Nat.dvd_of_mod_eq_zero ?_) fun r hr hr5 => ?_))
      · rw [sq4]; rcases (by omega : n % 5 = 1 ∨ n % 5 = 4) with h | h <;> simp [h]
      · interval_cases r <;> first | (norm_num at hr; done) | exact notp (by norm_num) (by intro s hs; interval_cases s <;> simp <;> omega)
  · have hfn : f n = 13 := by
      rw [feq]; refine mfeq (by norm_num) (Nat.dvd_of_mod_eq_zero ?_) fun r hr hr13 => ?_
      · rw [sq4]; rcases (by omega : n % 13 = 3 ∨ n % 13 = 10) with h | h <;> simp [h]
      · interval_cases r <;> first | (norm_num at hr; done) | exact notp (by norm_num) (by intro s hs; interval_cases s <;> simp <;> omega)
    have cs : f 13 = 173 ∧ f 173 = 37 ∧ f 37 = 1373 ∧ f 1373 = 1217 ∧ f 1217 = 97 ∧ f 97 = 9413 ∧ f 9413 = 89 ∧ f 89 = 5 := by
      simp only [feq]; norm_num
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := cs
    refine ⟨by simp [Function.iterate_succ_apply', hfn, c1, c2, c3, c4, c5, c6, c7, c8, Target], fun t ht => ?_⟩
    by_contra! hlt; interval_cases t <;> simp [Function.iterate_succ_apply', hfn, c1, c2, c3, c4, c5, c6, c7, Target] at ht <;> omega
