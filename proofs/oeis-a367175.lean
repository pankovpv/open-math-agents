import OMAStatements.S_oeis_a367175
import Mathlib

open Finset OMA.S_oeis_a367175

theorem OMA.solution : type_of% @OMA.S_oeis_a367175.main := fun n hn => by
  let s (k : ℕ) := ∑ x ∈ k.primeFactors, x
  let sig (k : ℕ) := ∑ x ∈ k.divisors, x
  have fin : ∀ i : Fin 69, 0 < i.1 → (a i ∣ (sig i : ℤ) ↔ i.1 ∈ ({1, 2, 3, 6, 14, 15, 35} : Finset ℕ)) := by decide +kernel
  by_cases ht : n < 69
  · exact fin ⟨n, ht⟩ hn
  refine iff_of_false (fun hd => ?_) (by simp; omega)
  change a n ∣ (sig n : ℤ) at hd
  have form (k : ℕ) : a k = (sig k : ℤ) - 2 * (s k : ℤ) := by
    rw [a]; dsimp [sig, s]; rw [Nat.primeFactors_eq_to_filter_divisors_prime, sum_filter]; push_cast
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by split_ifs <;> ring
  have h4 : sig n ≤ 4 * s n := by
    obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.2 (by omega : 1 < n)
    have : p ≤ s n := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    rw [form] at hd; by_contra!; have := Int.le_of_dvd (by omega) (dvd_sub hd dvd_rfl); omega
  have hle : n ≤ sig n := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self n hn.ne')
  have slp : ∀ S : Finset ℕ, (∀ x ∈ S, 2 ≤ x) → ∑ x ∈ S, x ≤ ∏ x ∈ S, x := fun S => by
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert x S hx ih =>
      intro hS; rw [sum_insert hx, prod_insert hx]
      have := hS x (mem_insert_self ..); have := ih fun y hy => hS y (mem_insert_of_mem hy)
      rcases S.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
      · simp
      have := single_le_sum (f := fun i => i) (fun i _ => Nat.zero_le i) hy; have := hS y (mem_insert_of_mem hy); nlinarith
  have hsub : n.primeFactors ⊆ {2, 3, 5, 7} := fun p hp => by
    have pp := Nat.prime_of_mem_primeFactors hp
    by_cases hp11 : p < 11
    · interval_cases p <;> norm_num at *
    obtain ⟨q, rfl⟩ := Nat.dvd_of_mem_primeFactors hp
    have hq : q ≠ 0 := by rintro rfl; simp at hn
    have hsq : s q ≤ q := (slp _ fun x hx => (Nat.prime_of_mem_primeFactors hx).two_le).trans (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q))
    have hS : s (p * q) ≤ p + s q := by
      dsimp [s]; rw [Nat.primeFactors_mul pp.ne_zero hq, pp.primeFactors]; by_cases hl : p ∈ q.primeFactors <;> simp [hl]
    have hq6 : q ≤ 6 := by nlinarith
    have nd : ¬ p ∣ q := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    rw [form, show s (p * q) = p + s q by dsimp [s]; rw [Nat.primeFactors_mul pp.ne_zero hq, pp.primeFactors]; simp [sum_insert fun h => nd (Nat.dvd_of_mem_primeFactors h)],
      show sig (p * q) = (p + 1) * sig q by dsimp [sig]; rw [(pp.coprime_iff_not_dvd.2 nd).sum_divisors_mul, pp.divisors]; simp [pp.ne_one.symm, add_comm]] at hd
    have hs : s 1 = 0 ∧ s 2 = 2 ∧ s 3 = 3 ∧ s 4 = 2 ∧ s 5 = 5 ∧ s 6 = 5 := by decide +kernel
    have hq1 : 1 ≤ q := by omega
    interval_cases q <;> simp [sig, Nat.divisors_ofNat, hs] at hd <;>
      first
      | have := Int.natAbs_le_of_dvd_ne_zero (dvd_sub hd (dvd_mul_left _ (-1))) (by omega); omega
      | have := Int.natAbs_le_of_dvd_ne_zero (dvd_sub hd (dvd_mul_left _ 1)) (by omega); omega
      | have := Int.natAbs_le_of_dvd_ne_zero (dvd_sub hd (dvd_mul_left _ 2)) (by omega); omega
      | have := Int.natAbs_le_of_dvd_ne_zero (dvd_sub hd (dvd_mul_left _ 3)) (by omega); omega
  have : s n ≤ 17 := (sum_le_sum_of_subset hsub).trans (by decide : ∑ x ∈ ({2, 3, 5, 7} : Finset ℕ), x ≤ 17)
  omega
