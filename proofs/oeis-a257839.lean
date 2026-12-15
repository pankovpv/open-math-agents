import OMAStatements.S_oeis_a257839
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

open OMA.S_oeis_a257839 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a257839.main) := by
  have hmul : ∀ (P : ℕ → Prop), P 1 → (∀ a b, P a → P b → P (a * b)) →
      ∀ n, 0 < n → (∀ r, r.Prime → r ∣ n → P r) → P n := by
    intro P h1 hm n; induction n using Nat.strongRecOn with | ind n ih =>
    intro hn hpr
    by_cases hn1 : n = 1
    · exact hn1 ▸ h1
    · obtain ⟨r, hrp, m, rfl⟩ := Nat.exists_prime_and_dvd hn1
      have hmpos := Nat.pos_of_mul_pos_left hn
      exact hm r m (hpr r hrp (dvd_mul_right r m))
        (ih m (lt_mul_of_one_lt_left hmpos hrp.one_lt) hmpos fun s hs hsm => hpr s hs (dvd_mul_of_dvd_right hsm r))
  intro hmain
  have hmem : HasESWithX 1129 (A257839 1129) :=
    Nat.sInf_mem (s := {x | HasESWithX 1129 x}) ⟨285, by norm_num, 29260, 99103620, by norm_num, by norm_num, by norm_num⟩
  have hcase := hmain 1129 (by norm_num)
  rw [show 1129 / 4 = 282 by norm_num] at hcase
  rcases hcase with h283 | h284
  · rw [h283] at hmem
    obtain ⟨_, y, z, hxy, hyz, heq⟩ := hmem
    have hy : 319507 < 3 * y := by nlinarith
    have hz : 319507 < 3 * z := by nlinarith
    have hprod : (3 * y - 319507) * (3 * z - 319507) = 283 ^ 2 * 1129 ^ 2 := by
      zify [hy.le, hz.le] at heq ⊢; nlinarith
    have hd : (3 * y - 319507) ∣ 283 ^ 2 * 1129 ^ 2 := ⟨_, hprod.symm⟩
    have hmod : (3 * y - 319507) % 3 = 1 :=
      hmul (fun x => x % 3 = 1) rfl (fun a b ha hb => by rw [Nat.mul_mod, ha, hb]) _
        (Nat.pos_of_dvd_of_pos hd (by norm_num)) fun r hrp hrd => by
          rcases hrp.dvd_mul.mp (dvd_trans hrd hd) with h | h
          · rw [(Nat.prime_dvd_prime_iff_eq hrp (by norm_num : Nat.Prime 283)).mp (hrp.dvd_of_dvd_pow h)]
          · rw [(Nat.prime_dvd_prime_iff_eq hrp (by norm_num : Nat.Prime 1129)).mp (hrp.dvd_of_dvd_pow h)]
    omega
  · rw [h284] at hmem
    obtain ⟨_, y, z, hxy, hyz, heq⟩ := hmem
    have hy : 320636 < 7 * y := by nlinarith
    have hz : 320636 < 7 * z := by nlinarith
    have hprod : (7 * y - 320636) * (7 * z - 320636) = 2 ^ 4 * 71 ^ 2 * 1129 ^ 2 := by
      zify [hy.le, hz.le] at heq ⊢; nlinarith
    have hd : (7 * y - 320636) ∣ 2 ^ 4 * 71 ^ 2 * 1129 ^ 2 := ⟨_, hprod.symm⟩
    have hmod : (7 * y - 320636) % 7 = 1 ∨ (7 * y - 320636) % 7 = 2 ∨ (7 * y - 320636) % 7 = 4 :=
      hmul (fun x => x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 4) (Or.inl rfl)
        (fun a b ha hb => by rw [Nat.mul_mod]; rcases ha with h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2 <;> simp [h1, h2]) _
        (Nat.pos_of_dvd_of_pos hd (by norm_num)) fun r hrp hrd => by
          rcases hrp.dvd_mul.mp (dvd_trans hrd hd) with h12 | h3
          · rcases hrp.dvd_mul.mp h12 with h1 | h2
            · rw [(Nat.prime_dvd_prime_iff_eq hrp (by norm_num : Nat.Prime 2)).mp (hrp.dvd_of_dvd_pow h1)]; decide
            · rw [(Nat.prime_dvd_prime_iff_eq hrp (by norm_num : Nat.Prime 71)).mp (hrp.dvd_of_dvd_pow h2)]; decide
          · rw [(Nat.prime_dvd_prime_iff_eq hrp (by norm_num : Nat.Prime 1129)).mp (hrp.dvd_of_dvd_pow h3)]; decide
    omega
