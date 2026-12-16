import OMAStatements.S_oeis_a330382

private def res (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | s + 1, e => (res m s (e / 2) ^ 2 * 2 ^ (e % 2)) % m

private theorem res_spec (m s e : ℕ) (he : e < 2 ^ s) : res m s e ≡ 2 ^ e [MOD m] := by
  induction s generalizing e with
  | zero => rw [pow_zero] at he; rw [show e = 0 by omega, res, pow_zero]
  | succ s ih =>
    rw [pow_succ] at he
    have h := ((ih (e / 2) (by omega)).pow 2).mul_right (2 ^ (e % 2))
    rw [← pow_mul, ← pow_add, show e / 2 * 2 + e % 2 = e by omega] at h
    exact (Nat.mod_modEq _ _).trans h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a330382.main) := by
  have lift {d e c z : ℕ} (hz : 2 ^ e = d * z + 1) (he : e ∣ c) : d ∣ 2 ^ c - 1 := by
    obtain ⟨j, rfl⟩ := he
    have h' := (hz.symm ▸ Nat.ModEq.modulus_mul_add.symm : 1 ≡ 2 ^ e [MOD d]).pow j
    rw [one_pow, ← pow_mul] at h'; exact h'.dvd'
  have cert (n m r : ℕ) (hn : 2 < n) (ev : Even (n - 1)) (bd : n < 2 ^ 96) (ex : res m 96 n = r + 1)
      (ma : 3 * (n - 1) ∣ m) (mb : 6 * n ∣ m) (cb : 1 ≡ r ^ 3 [MOD m]) (df : ¬ 2 ≡ r + 1 [MOD n - 1]) :
      ¬ ((2 ^ n - 1) ^ 3 - 1 ∣ 2 ^ ((2 ^ n - 1) ^ 3) - 2 ↔ n * (n - 1) ∣ 2 ^ n - 2) := by
    have h := res_spec m 96 n bd; rw [ex] at h
    have he : r ≡ 2 ^ n - 1 [MOD m] := Nat.ModEq.add_right_cancel' 1 (by rwa [Nat.sub_add_cancel (Nat.one_le_two_pow (n := n))])
    have hK := (cb.trans (he.pow 3)).dvd'
    intro iffC
    have hsuf : (2 ^ n - 1) ^ 3 - 1 ∣ 2 ^ ((2 ^ n - 1) ^ 3) - 2 := by
      have ha3 : 1 ≡ 2 ^ (n - 1) [MOD 3] := by
        obtain ⟨j, hj⟩ := ev; rw [hj, ← two_mul, pow_mul]
        simpa only [one_pow] using (show 1 ≡ 2 ^ 2 [MOD 3] by decide).pow j
      obtain ⟨u, hu⟩ := (Nat.modEq_iff_exists_eq_add (Nat.one_le_two_pow (n := n - 1))).mp ha3
      have h2 : 2 ^ n = 6 * u + 2 := by rw [show n = n - 1 + 1 by omega, pow_succ, hu]; ring
      let b := 1 + 3 * u * (2 + 4 * u); let c := (2 ^ n - 1) ^ 3 - 1
      have hc : (2 ^ n - 1) ^ 3 = 2 * (9 * u * b) + 1 := by rw [h2, show 6 * u + 2 - 1 = 6 * u + 1 by omega]; dsimp [b]; ring
      have h1 : 9 * u ∣ 2 ^ c - 1 := lift (z := 3 * u ^ 2 + 3 * u + 1) (by rw [mul_comm 3, pow_mul, hu]; ring) (ma.trans hK)
      have h2' : b ∣ 2 ^ c - 1 := lift (z := 3 * (6 * u + 3) * ((6 * u) ^ 3 + 6 * (6 * u) ^ 2 + 12 * (6 * u) + 7))
        (by rw [mul_comm 6, pow_mul, h2]; dsimp [b]; ring) (mb.trans hK)
      have cop : (9 * u).Coprime b := (((Nat.coprime_add_mul_left_right (3 * u) 1 (2 + 4 * u)).mpr (Nat.coprime_one_right _)).pow_left 2).of_dvd_left ⟨u, by ring⟩
      have both := Nat.mul_dvd_mul_left 2 (cop.mul_dvd_of_dvd_of_dvd h1 h2')
      have ec : c = 2 * (9 * u * b) := by simp only [c, hc, Nat.add_sub_cancel]
      change c ∣ 2 ^ ((2 ^ n - 1) ^ 3) - 2
      rw [show (2 ^ n - 1) ^ 3 = c + 1 by rw [ec, hc], pow_succ,
        show 2 ^ c * 2 - 2 = 2 * (2 ^ c - 1) by have := Nat.one_le_two_pow (n := c); omega]
      rwa [← ec] at both
    have hpred : n - 1 ∣ 2 ^ n - 2 := (dvd_mul_left (n - 1) n).trans (iffC.mp hsuf)
    exact df (((Nat.modEq_iff_dvd' (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ n))).mpr hpred).trans
      (h.symm.of_dvd ((dvd_mul_left (n - 1) 3).trans ma)))
  intro conj
  exact cert 36787631584482250430630197807 4059989512786788154208192091536930556656209538595952234326
    2116893626622816880503780767060524485538040140603057153873 (by decide) ⟨18393815792241125215315098903, by decide⟩
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (conj _ (by decide))
