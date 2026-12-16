import OMAStatements.S_oeis_a119347
import Mathlib

open OMA.S_oeis_a119347 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a119347.main := by
  have hsub (n : ℕ) : ((n.divisors.powerset.filter (·.Nonempty)).image (∑ d ∈ ·, d)) ⊆ Icc 1 (sigma n) := by
    intro j hj; obtain ⟨s, hs, rfl⟩ := mem_image.mp hj
    obtain ⟨hsu, d, hd⟩ := mem_filter.mp hs; rw [mem_powerset] at hsu
    exact mem_Icc.mpr ⟨(Nat.pos_of_mem_divisors (hsu hd)).trans_le (single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd), sum_le_sum_of_subset hsu⟩
  have ale (n : ℕ) : a n ≤ sigma n := by
    have h := card_le_card (hsub n); rw [Nat.card_Icc] at h; exact (show a n ≤ sigma n + 1 - 1 from h).trans (by omega)
  have aeq {n : ℕ} (hp : Practical n) : a n = sigma n := by
    have heq : ((n.divisors.powerset.filter (·.Nonempty)).image (∑ d ∈ ·, d)) = Icc 1 (sigma n) :=
      Subset.antisymm (hsub n) fun j hj => by
        obtain ⟨hj1, hj2⟩ := mem_Icc.mp hj; obtain ⟨s, hs, hsum⟩ := hp.2 j hj2
        exact mem_image.mpr ⟨s, mem_filter.mpr ⟨mem_powerset.mpr hs, nonempty_iff_ne_empty.mpr fun he => by rw [he, sum_empty] at hsum; omega⟩, hsum⟩
    have hc : a n = (Icc 1 (sigma n)).card := congrArg card heq; rw [Nat.card_Icc] at hc; omega
  have exHA (n : ℕ) (hn : 2 ≤ n) : ∃ h, 1 ≤ h ∧ h < n ∧ HighlyAbundant h ∧ ∀ m, 1 ≤ m → m < n → sigma m ≤ sigma h := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨1, le_rfl, by norm_num, ⟨le_rfl, fun _ _ _ => by omega⟩, fun m _ _ => by rw [show m = 1 by omega]⟩
    | succ n hn ih =>
      obtain ⟨h, h1, h2, hHA, hm⟩ := ih
      by_cases hc : sigma n ≤ sigma h
      · exact ⟨h, h1, by omega, hHA, fun m hm1 hm2 => (Nat.lt_succ_iff_lt_or_eq.mp hm2).elim (hm m hm1) (· ▸ hc)⟩
      · exact ⟨n, by omega, by omega, ⟨by omega, fun m hm1 hm2 => (hm m hm1 hm2).trans_lt (not_le.mp hc)⟩,
          fun m hm1 hm2 => (Nat.lt_succ_iff_lt_or_eq.mp hm2).elim (fun hlt => ((hm m hm1 hlt).trans_lt (not_le.mp hc)).le) (· ▸ le_rfl)⟩
  have small : ∀ n ∈ range 13, ((1 ≤ n ∧ ∀ m ∈ Icc 1 (n - 1), a m < a n) ↔
      ((1 ≤ n ∧ ∀ m ∈ Icc 1 (n - 1), sigma m < sigma n) ∧ n ≠ 3 ∧ n ≠ 10)) := by decide +kernel
  have sig10 : ∀ h ∈ Icc 1 10, sigma h < sigma 12 := by decide +kernel
  intro hyp n
  by_cases hn : n ≤ 12
  · have e (f : ℕ → ℕ) : (1 ≤ n ∧ ∀ m, 1 ≤ m → m < n → f m < f n) ↔ (1 ≤ n ∧ ∀ m ∈ Icc 1 (n - 1), f m < f n) :=
      ⟨fun ⟨h1, h2⟩ => ⟨h1, fun m hm => h2 m (mem_Icc.mp hm).1 (by have := (mem_Icc.mp hm).2; omega)⟩,
       fun ⟨h1, h2⟩ => ⟨h1, fun m hm1 hm2 => h2 m (mem_Icc.mpr ⟨hm1, by omega⟩)⟩⟩
    exact (e a).trans ((small n (mem_range.mpr (by omega))).trans (and_congr_left' (e sigma).symm))
  · refine ⟨fun hrec => ?_, fun ⟨hHA, _, _⟩ => ⟨hHA.1, fun m hm1 hm2 => by
      have := aeq (hyp n hHA (by omega)); have := hHA.2 m hm1 hm2; have := ale m; omega⟩⟩
    obtain ⟨h, h1, h2, hHA, hm⟩ := exHA n (by omega)
    have h12 : sigma 12 ≤ sigma h := hm 12 (by norm_num) (by omega)
    have hgt : 10 < h := by by_contra hle; have := sig10 h (mem_Icc.mpr ⟨h1, by omega⟩); omega
    have := aeq (hyp h hHA hgt); have := hrec.2 h h1 h2; have := ale n
    exact ⟨⟨hrec.1, fun m hm1 hm2 => by have := hm m hm1 hm2; omega⟩, by omega, by omega⟩
