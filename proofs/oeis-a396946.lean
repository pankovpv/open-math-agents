import OMAStatements.S_oeis_a396946
import Mathlib

private def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pmf f (a * a % m) (e / 2) m
    else a * pmf f (a * a % m) (e / 2) m % m

private lemma pe (f a e m : ℕ) : pmf f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [pmf]; split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]; congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul, ← pow_succ']; congr 2; omega

private def chk (p a : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (L.map fun qk => qk.1 ^ qk.2).prod == p - 1 && pmf 64 a (p - 1) p == 1 &&
    L.all fun qk => pmf 64 a ((p - 1) / qk.1) p != 1

private lemma hc5 : chk 5736805801 35 [(2, 3), (3, 1), (5, 2), (11, 1), (251, 1), (3463, 1)] = true := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a396946.main) := fun h => by
  have hp : Nat.Prime 5736805801 := by
    have hc := hc5
    simp only [chk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq, pe] at hc
    obtain ⟨⟨hpr, hpw⟩, hal⟩ := hc
    refine lucas_primality 5736805801 ((35 : ℕ) : ZMod 5736805801)
      (by rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpw, Nat.cast_one]) fun q hq hd he => ?_
    rw [← hpr] at hd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hL : qk.1.Prime := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hqk
      rcases hqk with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    obtain rfl : q = qk.1 := (Nat.prime_dvd_prime_iff_eq hq hL).mp (hq.dvd_of_dvd_pow hqr)
    apply hal qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (35 ^ ((5736805801 - 1) / qk.1)) 1 5736805801).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact he)
    rwa [Nat.mod_eq_of_lt (by norm_num : 1 < 5736805801)] at h2
  obtain ⟨m, hm | hm⟩ := h 5736805801 hp ⟨9415620, 29455769801, by norm_num, by norm_num, by norm_num⟩
    ⟨28684029005, 4858030414791218, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hm; have : m ^ 2 = 1434201450 := by linarith
    rcases le_or_gt 0 m with hm0 | hm0
    · by_cases hle : m ≤ 37870
      · nlinarith
      · have : 37871 ≤ m := by omega
        nlinarith
    · by_cases hle : -m ≤ 37870
      · nlinarith
      · have : 37871 ≤ -m := by omega
        nlinarith
  · norm_num at hm; omega
