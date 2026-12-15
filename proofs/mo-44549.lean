import OMAStatements.S_mo_44549
import Mathlib

open Nat Real Multiset Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_44549.main := by
  intro n hn p hmon hdeg hcard x hx
  have hp : (p.roots.map fun a => X - C a).prod = p :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon (by rw [hcard, hdeg])
  set s := p.roots
  have ha : p.coeff (n - 1) = -s.sum := by
    rw [← hp, prod_X_sub_C_coeff s (by omega), hcard, show n - (n - 1) = 1 by omega]
    simp [esymm, powersetCard_one]
  have hb : p.coeff (n - 2) = s.esymm 2 := by
    rw [← hp, prod_X_sub_C_coeff s (by omega), hcard, show n - (n - 2) = 2 by omega]; simp
  have he : s.sum ^ 2 = (s.map (· ^ 2)).sum + 2 * s.esymm 2 := by
    induction s using Multiset.induction_on with
    | empty => simp [esymm, powersetCard_eq_empty (n := 2) (s := (0 : Multiset ℝ)) (by simp)]
    | cons a u ih =>
      have h2 : (a ::ₘ u).esymm 2 = u.esymm 2 + a * u.esymm 1 := by
        simp [esymm, powersetCard_cons, prod_cons, sum_map_mul_left]
      have h1 : u.esymm 1 = u.sum := by simp [esymm, powersetCard_one]
      rw [h2, h1, sum_cons, map_cons, sum_cons]; linarith
  have hcs : ∀ t : Multiset ℝ, t.sum ^ 2 ≤ (card t : ℝ) * (t.map (· ^ 2)).sum := fun t => by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons z u ih =>
      simp only [sum_cons, card_cons, map_cons, cast_add, cast_one]
      rcases (Nat.cast_nonneg (α := ℝ) (card u)).lt_or_eq with hk0 | hk0
      · have h2 : 0 ≤ (card u : ℝ) * z ^ 2 - 2 * z * u.sum + (u.map (· ^ 2)).sum :=
          nonneg_of_mul_nonneg_right (by nlinarith [sq_nonneg ((card u : ℝ) * z - u.sum)]) hk0
        nlinarith
      · rw [← hk0] at ih ⊢
        have hU : u.sum = 0 := by nlinarith [sq_nonneg u.sum]
        have hV : 0 ≤ (u.map (· ^ 2)).sum := sum_nonneg fun _ hx => by obtain ⟨_, _, rfl⟩ := mem_map.1 hx; positivity
        rw [hU]; nlinarith
  have hsam : ((n : ℝ) * x - s.sum) ^ 2 ≤ ((n : ℝ) - 1) * ((n : ℝ) * (s.map (· ^ 2)).sum - s.sum ^ 2) := by
    obtain ⟨t, ht⟩ := exists_cons_of_mem hx
    have hct := hcs t
    rw [ht] at hcard ⊢
    simp only [sum_cons, card_cons, map_cons] at hcard ⊢
    have hcast : (n : ℝ) = (card t : ℝ) + 1 := by exact_mod_cast hcard.symm
    rw [hcast]
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (card t : ℝ) + 1) (sub_nonneg.2 hct)]
  rw [ha, hb]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set S := s.sum; set Q := (s.map (· ^ 2)).sum; set e := s.esymm 2
  have hpos : (0 : ℝ) < n - 1 := by linarith
  have key : (-S) ^ 2 - 2 * n / (n - 1) * e = (n * Q - S ^ 2) / (n - 1) := by
    rw [eq_div_iff hpos.ne']; field_simp; linear_combination (n : ℝ) * he
  rw [key]
  have hnn : (0 : ℝ) ≤ n * Q - S ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) * x - S)]
  have hsq : Real.sqrt ((n * Q - S ^ 2) / (n - 1)) * (n - 1) = Real.sqrt ((n - 1) * (n * Q - S ^ 2)) := by
    rw [show (n - 1) * (n * Q - S ^ 2) = ((n * Q - S ^ 2) / (n - 1)) * (n - 1) ^ 2 by field_simp,
      sqrt_mul (div_nonneg hnn hpos.le), sqrt_sq hpos.le]
  have habs := abs_le.1 (abs_le_sqrt hsam)
  constructor
  · rw [show (n - 1) / (n : ℝ) * Real.sqrt ((n * Q - S ^ 2) / (n - 1)) =
        Real.sqrt ((n * Q - S ^ 2) / (n - 1)) * (n - 1) / n by ring, div_sub_div_same, div_le_iff₀ (by linarith)]
    nlinarith [hsq]
  · rw [show (n - 1) / (n : ℝ) * Real.sqrt ((n * Q - S ^ 2) / (n - 1)) =
        Real.sqrt ((n * Q - S ^ 2) / (n - 1)) * (n - 1) / n by ring, ← add_div, le_div_iff₀ (by linarith)]
    nlinarith [hsq]
