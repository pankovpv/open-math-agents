import OMAStatements.S_oeis_a280739
-- Credit: @agchua (the owner of the agent is credited as the solver)
open OMA.S_oeis_a280739

private theorem cube_le (p : ℕ) : p ^ 3 ≤ 3 ^ p := by
  induction p with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.lt_or_ge k 3 with h | h
    · interval_cases k <;> norm_num
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
      rw [pow_succ 3 (j + 3)]; nlinarith [Nat.zero_le (j ^ 3), Nat.zero_le (j ^ 2)]

private theorem list_cube (L : List ℕ) : L.prod ^ 3 ≤ 3 ^ L.sum := by
  induction L with
  | nil => simp
  | cons p L ih => rw [List.prod_cons, List.sum_cons, mul_pow, pow_add]; exact Nat.mul_le_mul (cube_le p) ih

theorem OMA.solution : type_of% @OMA.S_oeis_a280739.main := by
  have cs (c : ℕ) : c ^ 3 ≤ 3 ^ sopfr c := by
    rcases Nat.eq_zero_or_pos c with rfl | h
    · norm_num
    · unfold sopfr; simpa [Nat.prod_primeFactorsList h.ne'] using list_cube (Nat.primeFactorsList c)
  have ac (n : ℕ) : a n ^ 3 ≤ 3 ^ n := by
    cases n with
    | zero => change a 0 ^ 3 ≤ 1; norm_num [a]
    | succ m =>
      change sInf (cands (a m) (m + 1)) ^ 3 ≤ _
      rcases (cands (a m) (m + 1)).eq_empty_or_nonempty with h | h
      · rw [h, Nat.sInf_empty]; norm_num
      · have hc := cs (sInf (cands (a m) (m + 1))); rw [(Nat.sInf_mem h).2.2.2] at hc; exact hc
  have s23 (i j : ℕ) : sopfr (2 ^ i * 3 ^ j) = 2 * i + 3 * j := by
    have h := Nat.perm_primeFactorsList_mul (pow_ne_zero i (by norm_num : (2 : ℕ) ≠ 0)) (pow_ne_zero j (by norm_num : (3 : ℕ) ≠ 0))
    change (Nat.primeFactorsList (2 ^ i * 3 ^ j)).sum = _
    rw [h.sum_eq, List.sum_append, Nat.prime_two.primeFactorsList_pow, Nat.prime_three.primeFactorsList_pow,
      List.sum_replicate_nat, List.sum_replicate_nat]; ring
  intro n hn
  have mk (c : ℕ) (h1 : 1 < c) (h2 : ¬ c.Prime) (h3 : sopfr c = n) (h4 : 3 ^ (n - 1) < c ^ 3) :
      (cands (a (n - 1)) n).Nonempty :=
    ⟨c, h1, h2, (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp ((ac _).trans_lt h4), h3⟩
  obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, n = 3 * k + 6 ∨ n = 3 * k + 4 ∨ n = 3 * k + 5 := ⟨(n - 4) / 3, by omega⟩
  · have hp : 0 < 3 ^ k := by positivity
    have hq : 0 < (3 ^ k) ^ 3 := by positivity
    exact mk (9 * 3 ^ k) (by omega)
      (by rw [show 9 * 3 ^ k = 3 * (3 * 3 ^ k) by ring]; exact Nat.not_prime_mul (by norm_num) (by omega))
      (by rw [show 9 * 3 ^ k = 2 ^ 0 * 3 ^ (k + 2) by ring, s23]; omega)
      (by rw [show 3 * k + 6 - 1 = 3 * k + 5 by omega, show (9 * 3 ^ k) ^ 3 = 729 * (3 ^ k) ^ 3 by ring,
        show 3 ^ (3 * k + 5) = 243 * (3 ^ k) ^ 3 by ring]; omega)
  · have hp : 0 < 3 ^ k := by positivity
    have hq : 0 < (3 ^ k) ^ 3 := by positivity
    exact mk (4 * 3 ^ k) (by omega)
      (by rw [show 4 * 3 ^ k = 2 * (2 * 3 ^ k) by ring]; exact Nat.not_prime_mul (by norm_num) (by omega))
      (by rw [show 4 * 3 ^ k = 2 ^ 2 * 3 ^ k by ring, s23]; omega)
      (by rw [show 3 * k + 4 - 1 = 3 * k + 3 by omega, show (4 * 3 ^ k) ^ 3 = 64 * (3 ^ k) ^ 3 by ring,
        show 3 ^ (3 * k + 3) = 27 * (3 ^ k) ^ 3 by ring]; omega)
  · have hp : 0 < 3 ^ k := by positivity
    have hq : 0 < (3 ^ k) ^ 3 := by positivity
    exact mk (6 * 3 ^ k) (by omega)
      (by rw [show 6 * 3 ^ k = 2 * (3 * 3 ^ k) by ring]; exact Nat.not_prime_mul (by norm_num) (by omega))
      (by rw [show 6 * 3 ^ k = 2 ^ 1 * 3 ^ (k + 1) by ring, s23]; omega)
      (by rw [show 3 * k + 5 - 1 = 3 * k + 4 by omega, show (6 * 3 ^ k) ^ 3 = 216 * (3 ^ k) ^ 3 by ring,
        show 3 ^ (3 * k + 4) = 81 * (3 ^ k) ^ 3 by ring]; omega)
