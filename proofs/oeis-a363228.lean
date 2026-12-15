import OMAStatements.S_oeis_a363228
import Mathlib

open OMA.S_oeis_a363228 in
theorem OMA.solution : type_of% @OMA.S_oeis_a363228.main := by
  have h4p (k : ℕ) : (4 : ℕ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  have hexp (j u : ℕ) (hu : Odd u) : exp4 (2 ^ j * u) = j / 2 := by
    have hu' := Nat.odd_iff.mp hu
    refine Nat.findGreatest_eq_iff.mpr ⟨?_, fun _ => ?_, fun k hk _ hd => ?_⟩
    · have := @Nat.lt_two_pow_self j; have := Nat.mul_le_mul_left (2 ^ j) (show 1 ≤ u by omega); omega
    · show 4 ^ (j / 2) ∣ 2 ^ j * u; rw [h4p]; exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) u
    · have hd' : 4 ^ k ∣ 2 ^ j * u := hd; rw [h4p] at hd'
      obtain ⟨t, ht⟩ := dvd_trans (pow_dvd_pow 2 (show j + 1 ≤ 2 * k by omega)) hd'
      have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ j) (show 2 ^ j * u = 2 ^ j * (2 * t) by rw [ht]; ring)
      omega
  have hfm (m : ℕ) : Nat.fib m % 16 = Nat.fib (m % 24) % 16 := by
    have h (r q : ℕ) : Nat.fib (r + 24 * q) % 16 = Nat.fib r % 16 := by
      induction q with
      | zero => simp
      | succ q ih =>
        have h24 : Nat.fib (r + 24 * q + 24) = Nat.fib (r + 24 * q) * 28657 + Nat.fib (r + 24 * q + 1) * 46368 :=
          Nat.fib_add (r + 24 * q) 23
        rw [show r + 24 * (q + 1) = r + 24 * q + 24 by ring]; omega
    simpa [Nat.mod_add_div] using h (m % 24) (m / 24)
  have htab : ∀ r < 24, (r % 6 = 0 → Nat.fib r % 8 = 0) ∧ (r % 6 = 1 → Nat.fib r % 2 = 1) ∧
      (r % 12 = 6 → Nat.fib r % 16 = 8) ∧ (r % 6 ≠ 0 → Nat.fib r % 4 ≠ 0) := by decide +kernel
  have hfp (m : ℕ) : (m % 6 = 0 → Nat.fib m % 8 = 0) ∧ (m % 6 = 1 → Nat.fib m % 2 = 1) ∧
      (m % 12 = 6 → Nat.fib m % 16 = 8) ∧ (m % 6 ≠ 0 → Nat.fib m % 4 ≠ 0) := by
    have h1 := hfm m; obtain ⟨t1, t2, t3, t4⟩ := htab (m % 24) (Nat.mod_lt _ (by norm_num))
    exact ⟨fun h => by have := t1 (by omega); omega, fun h => by have := t2 (by omega); omega,
      fun h => by have := t3 (by omega); omega, fun h => by have := t4 (by omega); omega⟩
  have hkey : ∀ n, 1 ≤ n → ∃ i u w, Odd u ∧ Odd w ∧ 9 ^ n - 1 = 2 ^ (i + 3) * u ∧ Nat.fib (6 * n) = 2 ^ (i + 3) * w := by
    intro n; induction n using Nat.strong_induction_on with | _ n ih =>
    intro hn
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨k, rfl⟩
    · obtain ⟨i, u, w, hu, hw, h9, hf⟩ := ih m (by omega) (by omega)
      have hpos : 0 < 9 ^ m := by positivity
      have hX : 9 ^ m = 2 ^ (i + 3) * u + 1 := by omega
      have p8 := (hfp (6 * m)).1 (by omega); have p1 := (hfp (6 * m + 1)).2.1 (by omega)
      have mono : Nat.fib (6 * m) ≤ Nat.fib (6 * m + 1) := Nat.fib_le_fib_succ
      obtain ⟨q, hq, hqo⟩ : ∃ q, 2 * Nat.fib (6 * m + 1) - Nat.fib (6 * m) = 2 * q ∧ q % 2 = 1 :=
        ⟨(2 * Nat.fib (6 * m + 1) - Nat.fib (6 * m)) / 2, by omega, by omega⟩
      refine ⟨i + 1, u * (2 ^ (i + 2) * u + 1), w * q, hu.mul ⟨2 ^ (i + 1) * u, by ring⟩,
        hw.mul (Nat.odd_iff.mpr hqo), ?_, ?_⟩
      · rw [pow_add, hX]; exact Nat.sub_eq_of_eq_add (by ring)
      · rw [show 6 * (m + m) = 2 * (6 * m) by ring, Nat.fib_two_mul, hq, hf]; ring
    · have hp9 : 9 ^ (2 * k + 1) % 16 = 9 := by
        clear ih hn; induction k with | zero => norm_num | succ k ih' =>
          rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, pow_add, Nat.mul_mod, ih']; norm_num
      have hf := (hfp (6 * (2 * k + 1))).2.2.1 (by omega)
      generalize 9 ^ (2 * k + 1) = X at hp9 ⊢
      refine ⟨0, (X - 1) / 8, Nat.fib (6 * (2 * k + 1)) / 8,
        Nat.odd_iff.mpr (by omega), Nat.odd_iff.mpr (by omega), ?_, ?_⟩ <;>
        (rw [show (2 : ℕ) ^ (0 + 3) = 8 by norm_num]; omega)
  refine ⟨fun n hn => by
      obtain ⟨i, u, w, hu, hw, h9, hf⟩ := hkey n hn
      show exp4 (9 ^ n - 1) = exp4 (Nat.fib (6 * n))
      rw [h9, hf, hexp _ _ hu, hexp _ _ hw],
    fun m hm h6 => by
      have h4 := (hfp m).2.2.2 (by omega)
      exact Nat.findGreatest_eq_iff.mpr ⟨Nat.zero_le _, fun h => (h rfl).elim,
        fun k hk _ hd => (by omega : ¬ 4 ∣ Nat.fib m) (dvd_trans (dvd_pow_self 4 (by omega)) hd)⟩⟩
