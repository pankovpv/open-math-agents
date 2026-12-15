import OMAStatements.S_oeis_a200218

open OMA.S_oeis_a200218

theorem OMA.solution : type_of% @OMA.S_oeis_a200218.main := by
  let P j := pw (2 * j + 1)
  let sg j : ℤ := (-1) ^ (j + 1)
  have hsg j : sg j ^ 2 = 1 := by dsimp only [sg]; rw [← pow_mul]; exact Even.neg_one_pow ⟨j + 1, by ring⟩
  have hP0 : P 0 = (682, 61) := by decide
  have hPs j : P (j + 1) = (930249 * (P j).1 + 125 * 83204 * (P j).2, 83204 * (P j).1 + 930249 * (P j).2) := by
    dsimp only [P]; rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, pw, pw]; apply Prod.ext <;> dsimp only <;> ring
  have hPn j : (P j).1 ^ 2 - 125 * (P j).2 ^ 2 = -1 := by
    induction j with | zero => rw [hP0]; norm_num | succ j ih => rw [hPs]; dsimp only; linear_combination ih
  have hPp j : 682 ≤ (P j).1 ∧ 61 ≤ (P j).2 := by
    induction j with | zero => rw [hP0]; norm_num | succ j ih => rw [hPs]; dsimp only; constructor <;> linarith
  have hkey (E F g : ℤ) (hg : g ^ 2 = 1) (hn : E ^ 2 - 125 * F ^ 2 = -1) :
      (E ^ 2 - 6 * g * E + 4) ^ 3 = 125 * (F * (E ^ 2 - 9 * g * E + 19)) ^ 2 + 27 * (2 * g * E - 11) := by
    linear_combination (-27 * E ^ 2 * (-4 * E ^ 2 + 8 * E * g + 375 * F ^ 2 - 16)) * hg +
      (E ^ 4 - 18 * E ^ 3 * g + 119 * E ^ 2 - 342 * E * g + 361) * hn
  have hxeq j : x (j + 1) = (((P j).1 : ℚ) ^ 2 - 6 * (sg j : ℚ) * (P j).1 + 4) / 5 := by
    have hg : (sg j : ℚ) ^ 2 = 1 := by exact_mod_cast hsg j
    have hs : (sg j : ℚ) = (-1) ^ (j + 1) := by dsimp only [sg]; push_cast; rfl
    unfold x t; rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, ← hs]
    linear_combination (((P j).1 : ℚ) ^ 2 / 5) * hg
  have haeq j : a (j + 1) = 27 * (2 * (sg j : ℚ) * (P j).1 - 11) / 125 := by
    have hyeq : y (j + 1) = (P j).2 * ((P j).1 ^ 2 - 9 * sg j * (P j).1 + 19) := by
      obtain ⟨hE, hF⟩ := hPp j
      have hg := hsg j; have hk := hkey (P j).1 (P j).2 (sg j) hg (hPn j); have hxe := hxeq j
      rw [y, round_eq, Int.floor_eq_iff]; push_cast
      generalize (P j).1 = E at hE hk hxe ⊢; generalize (P j).2 = F at hF hk ⊢; generalize x (j + 1) = xx at hxe ⊢
      have hER : (682 : ℝ) ≤ E := by exact_mod_cast hE
      have hFR : (61 : ℝ) ≤ F := by exact_mod_cast hF
      have hkR : ((E : ℝ) ^ 2 - 6 * (sg j : ℝ) * E + 4) ^ 3 =
          125 * ((F : ℝ) * ((E : ℝ) ^ 2 - 9 * (sg j : ℝ) * E + 19)) ^ 2 + 27 * (2 * (sg j : ℝ) * E - 11) := by exact_mod_cast hk
      have hx : (xx : ℝ) ^ 3 = ((F : ℝ) * ((E : ℝ) ^ 2 - 9 * (sg j : ℝ) * E + 19)) ^ 2 + 27 * (2 * (sg j : ℝ) * E - 11) / 125 := by
        rw [hxe]; push_cast; linear_combination hkR / 125
      have hgR : (sg j : ℝ) = 1 ∨ (sg j : ℝ) = -1 := by
        have h1 : (sg j : ℝ) ^ 2 = 1 := by exact_mod_cast hg
        have : ((sg j : ℝ) - 1) * ((sg j : ℝ) + 1) = 0 := by linear_combination h1
        rcases mul_eq_zero.1 this with h | h <;> [left; right] <;> linarith
      rw [hx]; generalize (sg j : ℝ) = g at hgR ⊢
      have hQ : (E : ℝ) ≤ (E : ℝ) ^ 2 - 9 * g * E + 19 := by rcases hgR with rfl | rfl <;> nlinarith
      have hY : (E : ℝ) ≤ (F : ℝ) * ((E : ℝ) ^ 2 - 9 * g * E + 19) := by nlinarith [mul_nonneg (show (0 : ℝ) ≤ F - 1 by linarith) (show (0 : ℝ) ≤ (E : ℝ) ^ 2 - 9 * g * E + 19 by linarith)]
      have hD1 : -((E : ℝ) / 2) ≤ 27 * (2 * g * E - 11) / 125 := by rcases hgR with rfl | rfl <;> linarith
      have hD2 : 27 * (2 * g * E - 11) / 125 ≤ (E : ℝ) / 2 := by rcases hgR with rfl | rfl <;> linarith
      generalize (F : ℝ) * ((E : ℝ) ^ 2 - 9 * g * E + 19) = Y at hY ⊢
      generalize 27 * (2 * g * E - 11) / 125 = D at hD1 hD2 ⊢
      have h5 := Real.le_sqrt_of_sq_le (show (Y - 1 / 2) ^ 2 ≤ Y ^ 2 + D by nlinarith)
      have h6 := (Real.sqrt_lt' (show 0 < Y + 1 / 2 by linarith)).2 (show Y ^ 2 + D < (Y + 1 / 2) ^ 2 by nlinarith)
      constructor <;> linarith
    rw [a, hxeq, hyeq]
    have hkQ : (((P j).1 : ℚ) ^ 2 - 6 * (sg j : ℚ) * (P j).1 + 4) ^ 3 =
        125 * (((P j).2 : ℚ) * (((P j).1 : ℚ) ^ 2 - 9 * (sg j : ℚ) * (P j).1 + 19)) ^ 2 +
          27 * (2 * (sg j : ℚ) * (P j).1 - 11) := by exact_mod_cast hkey (P j).1 (P j).2 (sg j) (hsg j) (hPn j)
    push_cast; linear_combination hkQ / 125
  intro n hn; obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
  change a (j + 4) = -1860497 * a (j + 3) + 1860497 * a (j + 2) + a (j + 1)
  rw [haeq (j + 3), haeq (j + 2), haeq (j + 1), haeq j]
  simp only [hPs (j + 2), hPs (j + 1), hPs j, sg]; push_cast; ring
