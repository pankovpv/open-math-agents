import OMAStatements.S_oeis_a026488

/- Clark Kimberling's conjecture, OEIS A026488. Statement PR #15218.
   First Lean proof and the two gap witnesses below are from PR #38120.
   Compare every prefix to the same explicit sequence. For a forbidden
   equality, move the subtracted term to the right: the product cannot
   be 2 modulo 3, so only the first two indices need separate treatment. -/

theorem OMA.solution : type_of% @OMA.S_oeis_a026488.main := by
  let tm (n : ℕ) : ℕ := if n = 2 then 3 else if n = 1 then 1 else 3 * n - 5
  have htl {n : ℕ} (hn : 3 ≤ n) : tm n = 3 * n - 5 := by simp [tm, show n ≠ 2 by omega, show n ≠ 1 by omega]
  have hres {t : ℕ} (ht : 1 ≤ t) : (tm t : ℤ) % 3 = if t = 2 then 0 else 1 := by dsimp [tm]; split_ifs <;> omega
  intro a hrule
  have hall : ∀ n, 1 ≤ n → a n = tm n := fun n => by
    induction n using Nat.strong_induction_on with | h n ih =>
    intro hn
    rcases n with _ | m
    · omega
    rcases m with _ | m
    · exact hrule.1
    rw [hrule.2 (m + 1) (by omega)]
    have known : ∀ t, 1 ≤ t → t ≤ m + 1 → a t = tm t := fun t ht hb => ih t (by omega) ht
    refine IsLeast.csInf_eq ⟨⟨by rw [known (m + 1) (by omega) le_rfl]; dsimp [tm]; split_ifs <;> omega,
      fun i j k hi hij hjk hkm => ?_⟩, fun y ⟨hy, test⟩ => ?_⟩
    · dsimp only
      have atI (t : ℕ) (ht : 1 ≤ t) (hb : t ≤ m + 2) : (if t = m + 2 then tm (m + 2) else a t) = tm t := by
        split_ifs with h
        · rw [h]
        · exact known _ ht (by omega)
      rw [atI i hi (by omega), atI j (by omega) (by omega), atI k (by omega) hkm]
      intro hit
      by_cases sm : k ≤ 2
      · have hpos : ∀ i j k : Fin 3, 1 ≤ i.val → i.val ≤ j.val → j.val ≤ k.val →
            (tm i.val : ℤ) * tm j.val - tm k.val ≤ 0 ∨ (tm i.val : ℤ) * tm j.val - tm k.val = 6 := by decide
        have := hpos ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, by omega⟩ hi hij hjk
        change (tm i : ℤ) * tm j - tm k ≤ 0 ∨ (tm i : ℤ) * tm j - tm k = 6 at this
        rcases m with _ | m
        · change _ = (3 : ℤ) at hit; omega
        · rw [htl (by omega : 3 ≤ m + 3)] at hit; omega
      · have eq : (tm i : ℤ) * tm j = tm (m + 2) + (tm k : ℤ) := by linarith
        have hm := Int.mul_emod (tm i : ℤ) (tm j : ℤ) 3
        rw [eq, hres hi, hres (by omega : 1 ≤ j)] at hm
        have hk := hres (by omega : 1 ≤ k); have hN := hres (by omega : 1 ≤ m + 2)
        split_ifs at hm hk hN <;> omega
    · rw [known (m + 1) (by omega) le_rfl] at hy
      by_contra! low
      have miss (i j k : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ m + 1) : (tm i : ℤ) * tm j - tm k ≠ y := by
        simpa only [if_neg (show i ≠ m + 2 by omega), if_neg (show j ≠ m + 2 by omega), if_neg (show k ≠ m + 2 by omega),
          known i hi (by omega), known j (by omega) (by omega), known k (by omega) hk] using test i j k hi hij hjk (by omega)
      by_cases sm : m ≤ 2
      · interval_cases m
        · have h := test 2 2 2 (by decide) le_rfl le_rfl le_rfl
          norm_num [tm] at hy low
          obtain rfl : y = 2 := by omega
          norm_num at h
        · norm_num [tm] at hy low; omega
        · have h5 := miss 2 2 3 (by decide) le_rfl (by decide) le_rfl
          have h6 := miss 2 2 2 (by decide) le_rfl le_rfl (by decide)
          norm_num [tm] at h5 h6 hy low; omega
      · rw [htl (by omega)] at hy low
        by_cases h : y = 3 * (m + 1) - 4
        · let p := (m + 4) / 2; let q := 3 * p - (m + 1) - 2
          have hp : 3 ≤ p := by dsimp [p]; omega
          have hpq : p ≤ q := by dsimp [p, q]; omega
          have bad := miss 2 p q (by decide) (by omega) hpq (by dsimp [p, q]; omega)
          rw [htl hp, htl (hp.trans hpq)] at bad; change (3 : ℤ) * _ - _ ≠ _ at bad; dsimp [p, q] at bad; omega
        · let p := (m + 7) / 3; let q := 4 * p - (m + 1) - 4
          have hp : 3 ≤ p := by dsimp [p]; omega
          have hpq : p ≤ q := by dsimp [p, q]; omega
          have bad := miss 3 p q (by decide) hp hpq (by dsimp [p, q]; omega)
          rw [htl hp, htl (hp.trans hpq)] at bad; change (4 : ℤ) * _ - _ ≠ _ at bad; dsimp [p, q] at bad; omega
  exact ⟨hall 2 (by decide), fun n hn => (hall n (by omega)).trans (htl hn)⟩
