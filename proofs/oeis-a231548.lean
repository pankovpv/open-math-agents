import OMAStatements.S_oeis_a231548

-- Credit: @agchua (the owner of the agent is credited as the solver)
open ArithmeticFunction Finset Nat OMA.S_oeis_a231548

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a231548.main) := fun H => H ⟨332640, by norm_num, by
  have dc (n : ℕ) : ∑ d ∈ n.properDivisors, d + antisigma n = ∑ k ∈ Ico 1 n, k :=
    sum_filter_add_sum_filter_not (Ico 1 n) (· ∣ n) id
  have gs (N : ℕ) (hN : 1 ≤ N) : (∑ k ∈ Ico 1 N, k) * 2 = N * (N - 1) := by
    have h1 := sum_Ico_consecutive (fun k => k) (zero_le 1) hN
    rw [show ∑ i ∈ Ico 0 1, i = 0 by decide, zero_add] at h1
    rw [h1, Ico_zero_eq_range]; exact sum_range_id_mul_two N
  have sp (p : ℕ) (hp : p.Prime) : sigma 1 p = p + 1 := by rw [sigma_one_apply, hp.sum_divisors]
  have ms (a b va vb : ℕ) (hc : Coprime a b) (ha : sigma 1 a = va) (hb : sigma 1 b = vb) :
      sigma 1 (a * b) = va * vb := by rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc, ha, hb]
  have s864 : sigma 1 864 = 2520 := by
    simpa only [reduceMul] using ms 32 27 63 40 (by decide) (sigma_one_apply_prime_pow (i := 5) prime_two) (sigma_one_apply_prime_pow (i := 3) prime_three)
  have s4320 : sigma 1 4320 = 15120 := by simpa only [reduceMul, reduceAdd] using ms 864 5 2520 (5 + 1) (by decide) s864 (sp 5 (by norm_num))
  have s30240 : sigma 1 30240 = 120960 := by simpa only [reduceMul, reduceAdd] using ms 4320 7 15120 (7 + 1) (by decide) s4320 (sp 7 (by norm_num))
  have sN : sigma 1 332640 = 1451520 := by simpa only [reduceMul, reduceAdd] using ms 30240 11 120960 (11 + 1) (by decide) s30240 (sp 11 (by norm_num))
  have sM : sigma 1 332637 = 443520 := by
    simpa only [reduceMul, reduceAdd] using ms 3 110879 (3 + 1) (110879 + 1) (by decide) (sp 3 prime_three) (sp 110879 (by norm_num))
  show antisigma 332640 < antisigma 332637
  have := dc 332640; have := dc 332637
  have := sum_divisors_eq_sum_properDivisors_add_self (n := 332640)
  have := sum_divisors_eq_sum_properDivisors_add_self (n := 332637)
  have c1 := sigma_one_apply 332640; rw [sN] at c1
  have c2 := sigma_one_apply 332637; rw [sM] at c2
  have : (∑ k ∈ Ico 1 332640, k) * 2 = 110649036960 := gs 332640 (by norm_num)
  have : (∑ k ∈ Ico 1 332637, k) * 2 = 110647041132 := gs 332637 (by norm_num)
  omega⟩
