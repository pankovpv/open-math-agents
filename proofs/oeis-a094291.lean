import OMAStatements.S_oeis_a094291

-- Credit: @vavo, @Squee451.

open OMA.S_oeis_a094291 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a094291.main := fun n _ => by
  let W (j k : ℕ) := (n - k).choose j * (n - j).choose k
  have veq (j k : ℕ) (h : j + k ≤ n) : value n (n - k) j = W j k := by simp only [value, W, Nat.sub_sub_self (show k ≤ n by omega)]
  have wle (j k : ℕ) (h : j + k ≤ n) : W j k ≤ a n := by
    rw [← veq j k h]; unfold a
    exact le_sup (f := fun p : ℕ × ℕ => value n p.1 p.2) (b := (n - k, j)) (by simp only [mem_filter, mem_product, mem_range]; omega)
  have bal : ∀ k j : ℕ, j ≤ k → j + k ≤ n → ∃ r s, (s = r ∨ s = r + 1) ∧ r + s ≤ n ∧ W j k ≤ W r s := fun k => by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro j hjk hdom
      by_cases hc : k ≤ j + 1
      · exact ⟨j, k, by omega, hdom, le_rfl⟩
      · obtain ⟨r, s, hrs, hd, hv⟩ := ih (k - 1) (by omega) (j + 1) (by omega) (by omega)
        have hstep : W j k ≤ W (j + 1) (k - 1) := by
          have c1 : (j + 1) * (n - k + 1).choose (j + 1) = (n - k + 1) * (n - k).choose j := by linarith [Nat.add_one_mul_choose_eq (n - k) j]
          have c2 : k * (n - j).choose k = (n - j) * (n - (j + 1)).choose (k - 1) := by
            have := Nat.add_one_mul_choose_eq (n - (j + 1)) (k - 1)
            rw [show n - (j + 1) + 1 = n - j by omega, show k - 1 + 1 = k by omega] at this; linarith
          have hid : (j + 1) * (n - j) * W (j + 1) (k - 1) = k * (n - k + 1) * W j k := by
            dsimp [W]; rw [show n - (k - 1) = n - k + 1 by omega]; linarith [congrArg₂ (· * ·) c1 c2.symm]
          have hf : (j + 1) * (n - j) ≤ k * (n - k + 1) := by
            rw [show n - j = k + (n - j - k) by omega, show n - k = j + (n - j - k) by omega]
            nlinarith [Nat.mul_le_mul_right (n - j - k) (show j + 1 ≤ k by omega)]
          exact Nat.le_of_mul_le_mul_left (hid ▸ Nat.mul_le_mul_right _ hf) (Nat.mul_pos (by omega) (by omega))
        exact ⟨r, s, hrs, hd, hstep.trans hv⟩
  let S := ((range (n + 1) ×ˢ range (n + 1)).filter fun p => p.2 ≤ p.1)
  obtain ⟨⟨i, j⟩, hp, hmax⟩ := exists_mem_eq_sup S ⟨(0, 0), by simp [S]⟩ fun p => value n p.1 p.2
  have hm : (i < n + 1 ∧ j < n + 1) ∧ j ≤ i := by simpa only [S, mem_filter, mem_product, mem_range] using hp
  have hdom : j + (n - i) ≤ n := by omega
  have hw : W j (n - i) = a n := by rw [← veq j (n - i) hdom, Nat.sub_sub_self (by omega : i ≤ n)]; exact hmax.symm
  have ⟨r, s, hr, hs, hv⟩ : ∃ r s, (s = r ∨ s = r + 1) ∧ r + s ≤ n ∧ W j (n - i) ≤ W r s :=
    if h : j ≤ n - i then bal (n - i) j h hdom else by simpa only [W, mul_comm] using bal j (n - i) (by omega) (by omega)
  exact ⟨r, s, hr, hs, (veq r s hs).trans (le_antisymm (wle r s hs) (hw ▸ hv))⟩
