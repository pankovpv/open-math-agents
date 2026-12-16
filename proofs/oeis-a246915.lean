import OMAStatements.S_oeis_a246915
import Mathlib
-- Credit: @PigeonLabs

open OMA.S_oeis_a246915

private def res (a n : ℕ) : ℕ → ℕ → ℕ
  | 0, e => a ^ e % n
  | j + 1, e => ((res a n j (e / 2)) ^ 2 * a ^ (e % 2)) % n

private lemma res_spec (a n j e : ℕ) : res a n j e = a ^ e % n := by
  induction j generalizing e with
  | zero => rfl
  | succ j ih =>
    rw [res, ih, ← Nat.mod_mul_mod ((a ^ (e / 2) % n) ^ 2) (a ^ (e % 2)) n,
      ← Nat.pow_mod, Nat.mod_mul_mod, ← pow_mul, ← pow_add, show e / 2 * 2 + e % 2 = e by omega]

private lemma lucas (n a : ℕ) (fs : List ℕ) (hn : 1 < n) (hprod : fs.prod = n - 1) (hf : ∀ p ∈ fs, Nat.Prime p)
    (hfull : res a n 44 (n - 1) = 1) (hshort : fs.all (fun p => res a n 44 ((n - 1) / p) != 1) = true) : Nat.Prime n := by
  have hpow (e : ℕ) : (a : ZMod n) ^ e = 1 ↔ res a n 44 e = 1 := by
    rw [res_spec, ← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hn]
  refine lucas_primality n (a : ZMod n) ((hpow _).mpr hfull) fun p hp hd he => ?_
  have hm := mem_list_primes_of_dvd_prod hp.prime (fun r hr => (hf r hr).prime) (hprod.symm ▸ hd)
  simpa [(hpow _).mp he] using List.all_eq_true.mp hshort p hm

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a246915.main) := by
  have mul {m n : ℕ} (h : Nat.Coprime m n) : sigma (m * n) = sigma m * sigma n := h.sum_divisors_mul
  have val {p : ℕ} (h : Nat.Prime p) : sigma p = 1 + p := by simp [sigma, h.divisors, h.ne_one.symm]
  have pA : Nat.Prime 47281563419 := by
    have h : Nat.Prime 66971053 := lucas _ 2 [2, 2, 3, 3, 47, 39581] (by decide) (by decide)
      (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (by decide +kernel) (by decide +kernel)
    exact lucas _ 2 [2, 353, 66971053] (by decide) (by decide)
      (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> first | exact h | norm_num)
      (by decide +kernel) (by decide +kernel)
  have pB : Nat.Prime 4609952433353 := by
    have h : Nat.Prime 1159444777 := lucas _ 5 [2, 2, 2, 3, 7, 43, 160499] (by decide) (by decide)
      (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (by decide +kernel) (by decide +kernel)
    exact lucas _ 5 [2, 2, 2, 7, 71, 1159444777] (by decide) (by decide)
      (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h | norm_num)
      (by decide +kernel) (by decide +kernel)
  have iL : sigma 9219904866705 = 15886605309120 := by
    change sigma (3 * 5 * 13 * 47281563419) = _
    rw [mul, mul, mul, val pA, val (by norm_num : Nat.Prime 13), val (by norm_num : Nat.Prime 5), val Nat.prime_three] <;> decide
  have iR : sigma 9219904866706 = 13829857300062 := by
    change sigma (2 * 4609952433353) = _; rw [mul, val pB, val Nat.prime_two]; decide
  have oL : sigma 25106510175825 = 45376801254400 := by
    change sigma (3 * 25 * 13 * 67 * 7219 * 53239) = _
    rw [mul, mul, mul, mul, mul, val Nat.prime_three, show sigma 25 = 31 by decide +kernel,
      val (by norm_num : Nat.Prime 13), val (by norm_num : Nat.Prime 67), val (by norm_num : Nat.Prime 7219),
      val (by norm_num : Nat.Prime 53239)] <;> decide
  have oR : sigma 23049762166768 = 45376801254400 := by
    change sigma (16 * 109 * 151 * 9043 * 9679) = _
    rw [mul, mul, mul, mul, show sigma 16 = 31 by decide +kernel, val (by norm_num : Nat.Prime 109),
      val (by norm_num : Nat.Prime 151), val (by norm_num : Nat.Prime 9043), val (by norm_num : Nat.Prime 9679)] <;> decide
  intro claim
  have h := claim 9219904866705 (by decide)
  rw [show (9219904866705 : ℕ) + 1 = 9219904866706 by decide, iL, iR,
    show (9219904866705 : ℕ) + 15886605309120 = 25106510175825 by decide,
    show (9219904866706 : ℕ) + 13829857300062 = 23049762166768 by decide, oL, oR] at h
  exact (by decide : ¬ 12 ∣ 45376801254400) (h rfl)
