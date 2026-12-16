import OMAStatements.S_oeis_a301653

open OMA.S_oeis_a301653 Finset PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a301653.main := fun n => by
  let g (m k : ℕ) := (if k = 0 then 0 else m.choose (k - 1)) + m.choose (k + 1)
  have Tadd : ∀ m k, T m k + (if k = m + 1 then 1 else 0) = g m k := fun m => by
    induction m with
    | zero => rintro (_ | _ | j) <;> simp [T, g, Nat.choose_eq_zero_of_lt]
    | succ m ih =>
      rintro (_ | j)
      · simp [T, g]
      · by_cases h1 : j + 1 < m + 1
        · have e1 := ih (j + 1); have e2 := ih j
          rw [if_neg (by omega), add_zero] at e1 e2
          rw [T, if_pos h1, if_neg (by omega), add_zero, e1, e2]
          rcases j with _ | i <;> simp [g, Nat.choose_succ_succ] <;> ring
        · by_cases h2 : j = m
          · subst h2; simp [T, g]
          · rw [T, if_neg h1, if_neg (by omega)]; simp only [g, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
            by_cases h3 : j = m + 1
            · subst h3; simp [Nat.choose_eq_zero_of_lt]
            · rw [if_neg (by omega), Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
  have sumA (m : ℕ) : ∑ k ∈ range (m + 1), (m - k).choose k = Nat.fib (m + 1) := by
    rw [Nat.fib_succ_eq_sum_choose, ← Nat.sum_antidiagonal_swap]
    exact (Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => j.choose i) m).symm
  have sum1 : ∑ k ∈ range (n + 1), (if k = 0 then 0 else (n - k).choose (k - 1)) = Nat.fib n := by
    rw [sum_range_succ']; simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, if_true, add_zero]
    rcases n with _ | m
    · simp
    · simpa [Nat.add_sub_add_right] using sumA m
  have sum2 : ∑ k ∈ range (n + 1), (n - k).choose (k + 1) + 1 = Nat.fib (n + 2) := by
    have := sumA (n + 1); rw [sum_range_succ'] at this; simpa [Nat.add_sub_add_right] using this
  have sumP : ∑ k ∈ range (n + 1), (if k = n - k + 1 then 1 else 0) = if n % 2 = 1 then 1 else 0 := by
    rw [sum_congr rfl fun k hk => show (if k = n - k + 1 then 1 else 0) = if n % 2 = 1 then (if k = (n + 1) / 2 then 1 else 0) else 0 by
      rw [mem_range] at hk; split_ifs <;> omega]
    by_cases ho : n % 2 = 1
    · simp only [if_pos ho]; rw [sum_ite_eq', if_pos (by rw [mem_range]; omega)]
    · simp [ho]
  have diag : ∑ k ∈ range (n + 1), T (n - k) k + (if n % 2 = 1 then 1 else 0) + 1 = Nat.fib n + Nat.fib (n + 2) := by
    have h1 : ∑ k ∈ range (n + 1), (T (n - k) k + (if k = n - k + 1 then 1 else 0)) = ∑ k ∈ range (n + 1), g (n - k) k :=
      sum_congr rfl fun k _ => Tadd (n - k) k
    rw [sum_add_distrib, sumP] at h1; simp only [g, sum_add_distrib, sum1] at h1; rw [h1, ← sum2]; ring
  let c (m : ℕ) : ℚ := Nat.fib m + Nat.fib (m + 2) - 1 - if m % 2 = 1 then 1 else 0
  have hmc : mk c * ((1 - X) * (1 + X) * (1 - X - X ^ 2)) = (X * (1 + 2 * X) : ℚ⟦X⟧) := by
    ext m
    rw [show ((1 - X) * (1 + X) * (1 - X - X ^ 2) : ℚ⟦X⟧) = 1 - X ^ 1 - (X ^ 2 + X ^ 2) + X ^ 3 + X ^ 4 by ring,
      show (X * (1 + 2 * X) : ℚ⟦X⟧) = X ^ 1 + X ^ 2 + X ^ 2 by ring]
    simp only [mul_sub, mul_add, mul_one, mul_comm (mk c) (X ^ _), map_sub, map_add, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
    rcases m with _ | _ | _ | _ | m <;> simp [c, Nat.fib_add_two] <;> norm_num
    have : (m + 4) % 2 = m % 2 ∧ (m + 3) % 2 = (m + 1) % 2 := by omega
    simp only [show m + 1 + 1 + 1 + 1 = m + 4 by ring, this.1, this.2]; ring
  have h := congrArg (Nat.cast : ℕ → ℚ) diag
  unfold a; rw [← hmc, mul_assoc, PowerSeries.mul_inv_cancel _ (by simp), mul_one, coeff_mk]
  dsimp [c]; push_cast at h; split_ifs at h ⊢ <;> linarith
