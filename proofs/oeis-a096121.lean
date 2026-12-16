import OMAStatements.S_oeis_a096121

-- Formal statement by @KoaOkano. Proof by @grp06.

open OMA.S_oeis_a096121 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a096121.main := fun m => by
  classical
  let Z2 (a b k : ℕ) := k.factorial * a.choose k * b.choose k
  let Z4 (n k : ℕ) := Z2 ((n + k + 1) / 2) ((n + k) / 2) k
  let Z5 (n : ℕ) := ∑ k ∈ range (n + 1), Z4 n k
  have hZ6 : Fintype.card (RookWalk m) = 2 * (m + 1).factorial * Z5 m := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_perm, Fintype.card_fin,
      show ∀ s t, Fintype.card (StarPositions s t) = s.choose t from fun s t => by simpa using Fintype.card_finset_len (α := Fin s) t]
    calc _ = ∑ k : Fin (m + 1), 2 * (m + 1).factorial * Z4 m k.1 := sum_congr rfl fun k _ => by dsimp [Z4, Z2]; ring
      _ = _ := by rw [← mul_sum, Fin.sum_univ_eq_sum_range (Z4 m) (m + 1)]
  have hZ11 : ∀ n, Z5 n = continuant (n + 1) := fun n => by
    induction n using Nat.twoStepInduction with
    | zero => rfl
    | one => norm_num [Z5, sum_range_succ, Z4, Z2, continuant, Nat.choose]
    | more n ih0 ih1 =>
      have hZ9 (k : ℕ) (hk : k ≤ n + 1) : Z4 (n + 2) (k + 1) = Z4 n (k + 1) + (n + 2) * Z4 (n + 1) k := by
        let a := (n + 1 + k + 1) / 2; let b := (n + 1 + k) / 2
        have w3 : Z2 (a + 1) (b + 1) (k + 1) = Z2 a b (k + 1) + (a + b - k + 1) * Z2 a b k := by
          dsimp [Z2]
          calc _ = (k + 1).factorial * a.choose (k + 1) * b.choose (k + 1) + (a.choose (k + 1) * (k + 1)) * k.factorial * b.choose k +
                (b.choose (k + 1) * (k + 1)) * k.factorial * a.choose k + (k + 1) * (k.factorial * a.choose k * b.choose k) := by
                  rw [Nat.choose_succ_succ' a k, Nat.choose_succ_succ' b k, Nat.factorial_succ k]; ring
            _ = _ := by rw [Nat.choose_succ_right_eq a k, Nat.choose_succ_right_eq b k, show a + b - k + 1 = (a - k) + (b - k) + (k + 1) by dsimp [a, b]; omega]; ring
        dsimp [Z4]
        rw [show (n + 2 + (k + 1) + 1) / 2 = a + 1 by dsimp [a]; omega, show (n + 2 + (k + 1)) / 2 = b + 1 by dsimp [b]; omega,
          show (n + (k + 1) + 1) / 2 = a by dsimp [a]; omega, show (n + (k + 1)) / 2 = b by dsimp [b]; omega, w3,
          show a + b - k + 1 = n + 2 by dsimp [a, b]; omega]
      have hZ8 (k : ℕ) (h : n < k) : Z4 n k = 0 := by simp [Z4, Z2, Nat.choose_eq_zero_of_lt (show (n + k) / 2 < k by omega)]
      have hZ7 (j : ℕ) : Z4 j 0 = 1 := by simp [Z4, Z2]
      have w8 : (∑ k ∈ range (n + 2), Z4 n (k + 1)) + 1 = Z5 n := by
        rw [sum_range_succ (fun k => Z4 n (k + 1)) (n + 1), hZ8 (n + 1 + 1) (by omega), add_zero,
          sum_range_succ (fun k => Z4 n (k + 1)) n, hZ8 (n + 1) (by omega), add_zero]
        simpa only [Z5, hZ7] using (sum_range_succ' (Z4 n) n).symm
      have hZ10 : Z5 (n + 2) = (n + 2) * Z5 (n + 1) + Z5 n := by
        rw [show Z5 (n + 2) = (∑ k ∈ range (n + 2), Z4 (n + 2) (k + 1)) + 1 by simpa only [Z5, hZ7] using sum_range_succ' (Z4 (n + 2)) (n + 2),
          sum_congr rfl fun k hk => hZ9 k (by have := mem_range.mp hk; omega), sum_add_distrib, ← mul_sum, ← w8]
        dsimp [Z5]; ac_rfl
      rw [hZ10, ih1, ih0]; rfl
  rw [hZ6, hZ11]
