import OMAStatements.S_oeis_a015126
import Mathlib.Tactic.NormNum.Prime

-- Credit: witnesses of @sturdy4days (desk note 142972)
-- uses note #142972

private abbrev t : ℕ := 25387551686656
private abbrev oddW : ℕ := 51878909956305
private abbrev evenW : ℕ := 50973714157568
private def possible : Finset ℕ := {2, 3, 5, 17, 47, 257, 11777, 65537, 188417, 12348030977}
private def divs : Finset ℕ := {2, 3, 5, 7, 11, 17, 19, 31, 37, 67, 97, 149, 499, 641, 647, 1031, 1123, 552841}
private def oddParts : Finset ℕ := {1, 23, 257, 5911}

set_option maxRecDepth 10000 in
private lemma sieve : ∀ i : Fin 33, ∀ b ∈ oddParts,
    let p := 2 ^ i.1 * b + 1
    p ∈ possible ∨ ∃ q ∈ divs, 1 < q ∧ q < p ∧ q ∣ p := by decide +kernel

private def prodP (s : Finset ℕ) := ∏ p ∈ s, p
private def prodPred (s : Finset ℕ) := ∏ p ∈ s, (p - 1)

set_option maxRecDepth 20000 in
private lemma test_supports : ∀ s ∈ possible.powerset,
    let m := t * prodP s / prodPred s
    t * prodP s = m * prodPred s → (2 ∣ m → 2 ∈ s) → (23 ∣ m → 23 ∈ s) → (257 ∣ m → 257 ∈ s) → evenW ≤ m := by
  decide +kernel

open OMA.S_oeis_a015126 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a015126.main) := fun h => by
  have block (p a n : ℕ) (hp : p.Prime) (ha : 0 < a) (hc : (p ^ a).Coprime n) :
      (p ^ a * n).totient = p ^ (a - 1) * (p - 1) * n.totient := by
    rw [Nat.totient_mul hc, Nat.totient_prime_pow hp ha]
  have odd_tot : oddW.totient = t := by
    rw [show oddW = 3 ^ 1 * (5 ^ 1 * (17 ^ 1 * (47 ^ 1 * (257 ^ 2 * (65537 ^ 1 * 1))))) by rfl]
    repeat rw [block _ _ _ (by norm_num) (by decide) (by decide)]
    decide
  have even_tot : evenW.totient = t := by
    rw [show evenW = 2 ^ 12 * (257 ^ 2 * (188417 ^ 1 * 1)) by rfl]
    repeat rw [block _ _ _ (by norm_num) (by decide) (by decide)]
    decide
  have lb {n : ℕ} (ht : n.totient = t) : evenW ≤ n := by
    have hn : n ≠ 0 := by rintro rfl; norm_num [t] at ht
    have hsup : n.primeFactors ⊆ possible := fun p hp => by
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpred := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
      rw [Nat.totient_prime hpr, ht] at hpred
      obtain ⟨a, b, ha, hb, hab⟩ := exists_dvd_and_dvd_of_dvd_mul (show p - 1 ∣ 2 ^ 32 * 5911 from hpred)
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 ha
      have hbp : b ∈ oddParts := by
        obtain ⟨x, y, hx, hy, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (show b ∣ 23 * 257 from hb)
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 23)).1 hx with rfl | rfl <;>
          rcases (Nat.dvd_prime (by norm_num : Nat.Prime 257)).1 hy with rfl | rfl <;> decide
      have hs := sieve ⟨i, by omega⟩ b hbp; dsimp only at hs
      rw [show 2 ^ i * b + 1 = p by have := hpr.one_lt; omega] at hs
      rcases hs with h | ⟨q, _, h1, hlt, hdiv⟩
      · exact h
      · rcases hpr.eq_one_or_self_of_dvd _ hdiv with h | h <;> omega
    let s := n.primeFactors
    have hprod : t * prodP s = n * prodPred s := ht ▸ Nat.totient_mul_prod_primeFactors n
    have hpos : 0 < prodPred s := Finset.prod_pos fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
    have hc : t * prodP s / prodPred s = n := by rw [hprod, Nat.mul_div_cancel _ hpos]
    have h := test_supports s (Finset.mem_powerset.mpr hsup); dsimp only at h; rw [hc] at h
    exact h hprod (fun hd => Nat.prime_two.mem_primeFactors hd hn)
      (fun hd => (by norm_num : Nat.Prime 23).mem_primeFactors hd hn)
      (fun hd => (by norm_num : Nat.Prime 257).mem_primeFactors hd hn)
  have hlp : aSeq oddW = evenW := Nat.le_antisymm
    (Nat.find_min' _ (even_tot.trans odd_tot.symm))
    (lb ((Nat.find_spec (⟨oddW, rfl⟩ : ∃ k : ℕ, k.totient = oddW.totient)).trans odd_tot))
  have ho := h oddW (by decide)
  rw [hlp] at ho; exact (by decide : ¬ Odd evenW) ho
