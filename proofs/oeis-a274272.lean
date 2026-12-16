import OMAStatements.S_oeis_a274272

open Finset OMA.S_oeis_a274272

private def G (N : ℕ) : ℕ := ∑ c ∈ range (N / 3 + 1), ((N - c) / 2 + 1 - c)
private def S (N : ℕ) : ℕ := ∑ d ∈ range (N / 4 + 1), ∑ c ∈ Icc d ((N - d) / 3), ∑ _b ∈ Icc c ((N - c - d) / 2), 1

private lemma Gc (N : ℕ) :
    12 * G N = N ^ 2 + 6 * N + 5 + (if N % 2 = 0 then 3 else 0) + (if N % 3 = 0 then 4 else 0) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases h : N < 3
    · interval_cases N <;> decide
    · obtain ⟨M, rfl⟩ : ∃ M, N = M + 3 := ⟨N - 3, by omega⟩
      have hG : G (M + 3) = G M + ((M + 3) / 2 + 1) := by
        rw [G, G, show (M + 3) / 3 + 1 = M / 3 + 1 + 1 by omega, sum_range_succ']
        simp only [Nat.sub_zero]; congr 1
        exact sum_congr rfl fun c hc => by simp only [mem_range] at hc; omega
      have ihM := ih M (by omega)
      rw [hG, Nat.add_mod_right]
      have : 12 * ((M + 3) / 2 + 1) + (if M % 2 = 0 then 3 else 0) = 6 * M + 27 + (if (M + 3) % 2 = 0 then 3 else 0) := by split_ifs <;> omega
      have : (M + 3) ^ 2 = M ^ 2 + 6 * M + 9 := by ring
      linarith

private lemma Sc (N : ℕ) (hodd : N % 2 = 1) :
    144 * S N + 16 * (N % 3) = N ^ 3 + 15 * N ^ 2 + 63 * N + 81 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases h : N < 4
    · interval_cases N <;> first | omega | decide
    · obtain ⟨M, rfl⟩ : ∃ M, N = M + 4 := ⟨N - 4, by omega⟩
      have hS : S (M + 4) = G (M + 4) + S M := by
        rw [S, S, show (M + 4) / 4 + 1 = M / 4 + 1 + 1 by omega, sum_range_succ', add_comm]
        congr 1
        · simp [G, show Icc 0 ((M + 4) / 3) = range ((M + 4) / 3 + 1) by ext; simp]
        · refine sum_congr rfl fun d hd => ?_
          simp only [mem_range] at hd
          rw [show (M + 4 - (d + 1)) / 3 = (M - d) / 3 + 1 by omega, ← map_add_right_Icc d ((M - d) / 3) 1, sum_map]
          exact sum_congr rfl fun c hc => by simp only [mem_Icc] at hc; simp; omega
      have ihM := ih M (by omega) (by omega)
      have hG : 12 * G (M + 4) = (M + 4) ^ 2 + 6 * (M + 4) + 5 + (if (M + 4) % 3 = 0 then 4 else 0) := by
        simpa [show (M + 4) % 2 ≠ 0 by omega] using Gc (M + 4)
      rw [hS]
      have : 16 * ((M + 4) % 3) + 12 * (if (M + 4) % 3 = 0 then 4 else 0) = 16 * (M % 3) + 16 := by split_ifs <;> omega
      have : (M + 4) ^ 3 + 15 * (M + 4) ^ 2 + 63 * (M + 4) + 81 =
          12 * ((M + 4) ^ 2 + 6 * (M + 4) + 5) + (M ^ 3 + 15 * M ^ 2 + 63 * M + 81) + 16 := by ring
      linarith

private lemma cf (n : ℕ) :
    144 * (a n : ℤ) = 57 + 8 * (-1) ^ n + 63 * 5 ^ n + 3 * 5 ^ (1 + 2 * n) + 125 ^ n := by
  have hsign (k : ℕ) : (-1 : ℤ) ^ k = 1 - 2 * ((k % 2 : ℕ) : ℤ) := by
    induction k with | zero => norm_num | succ k ih => rw [pow_succ, ih]; omega
  have h5 : 5 ^ n % 2 = 1 ∧ 5 ^ n % 3 = 1 + n % 2 := by
    induction n with
    | zero => decide
    | succ n ih =>
      refine ⟨by rw [pow_succ, Nat.mul_mod, ih.1], ?_⟩
      rw [pow_succ, Nat.mul_mod, ih.2, Nat.add_mod]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  have hs := hsign n
  have hz : (144 : ℤ) * a n + 16 * ((5 ^ n % 3 : ℕ) : ℤ) =
      ((5 : ℤ) ^ n) ^ 3 + 15 * ((5 : ℤ) ^ n) ^ 2 + 63 * (5 : ℤ) ^ n + 81 := by
    exact_mod_cast Sc (5 ^ n) h5.1
  have : (125 : ℤ) ^ n = ((5 : ℤ) ^ n) ^ 3 := by rw [show (125 : ℤ) = 5 ^ 3 by norm_num, ← pow_mul, mul_comm, pow_mul]
  have : (5 : ℤ) ^ (1 + 2 * n) = 5 * ((5 : ℤ) ^ n) ^ 2 := by rw [pow_add, pow_mul']; ring
  rw [h5.2, Nat.cast_add, Nat.cast_one] at hz; linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a274272.main := by
  refine ⟨cf, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  change (a (m + 5) : ℤ) = 155 * a (m + 4) - 3874 * a (m + 3) + 15470 * a (m + 2) + 3875 * a (m + 1) - 15625 * a m
  have h0 := cf (m + 5); have h1 := cf (m + 4); have h2 := cf (m + 3)
  have h3 := cf (m + 2); have h4 := cf (m + 1); have h5 := cf m
  have f (k : ℕ) : (5 : ℤ) ^ (1 + 2 * (m + k)) = 25 ^ k * 5 ^ (1 + 2 * m) := by
    rw [show 1 + 2 * (m + k) = 2 * k + (1 + 2 * m) by omega, pow_add, pow_mul]; norm_num
  simp only [f, pow_add] at h0 h1 h2 h3 h4 h5
  norm_num at h0 h1 h2 h3 h4 h5; linarith
