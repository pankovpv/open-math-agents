import OMAStatements.S_oeis_a375888
import Mathlib

open OMA.S_oeis_a375888

private lemma prepend {k n : ℕ} (hk : k ≠ 1) (h : InRow n (T k)) :
    InRow (n + if k < T k then 1 else 0) k := by
  obtain ⟨m, h1, h2, h3⟩ := h
  refine ⟨m + 1, by rw [Function.iterate_succ_apply]; exact h1, fun i hi => ?_, ?_⟩
  · cases i with | zero => simpa using hk | succ j => rw [Function.iterate_succ_apply]; exact h2 j (by omega)
  · rw [Finset.card_filter] at h3 ⊢; rw [Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id] at h3 ⊢; rw [← h3]; congr

private lemma dbl {k n : ℕ} (hk : 0 < k) (h : InRow n k) : InRow n (2 * k) := by
  have he : T (2 * k) = k := by unfold T; rw [if_pos (by omega)]; omega
  have := prepend (k := 2 * k) (by omega) (he.symm ▸ h)
  rwa [he, if_neg (by omega)] at this

private lemma odd_step {k n : ℕ} (hk : k % 2 = 1) (hk1 : k ≠ 1) (h : InRow n (3 * k + 1)) : InRow (n + 1) k := by
  have ho : T k = 3 * k + 1 := by unfold T; rw [if_neg (by omega)]
  have := prepend hk1 (ho.symm ▸ h); rwa [ho, if_pos (by omega)] at this

theorem OMA.solution : type_of% @OMA.S_oeis_a375888.main := by
  have one_row : InRow 0 1 := ⟨0, rfl, by simp, by rw [Finset.range_zero, Finset.filter_empty, Finset.card_empty]⟩
  have exists_odd : ∀ r, ∃ t : ℕ, t % 2 = 1 ∧ t % 3 ≠ 0 ∧ InRow r t := fun r => by
    induction r with
    | zero => exact ⟨1, by norm_num, by norm_num, one_row⟩
    | succ r ih =>
      obtain ⟨t, h2, h3, ht⟩ := ih
      have d1 := dbl (by omega) ht; have d2 := dbl (by omega) d1; have d3 := dbl (by omega) d2
      have d4 := dbl (by omega) d3; have d5 := dbl (by omega) d4; have d6 := dbl (by omega) d5
      have key (c x : ℕ) (hc : InRow r (c * t)) (e : 3 * x + 1 = c * t) (a : x % 2 = 1) (b : x % 3 ≠ 0) (c1 : x ≠ 1) :
          ∃ t, t % 2 = 1 ∧ t % 3 ≠ 0 ∧ InRow (r + 1) t := ⟨x, a, b, odd_step a c1 (e.symm ▸ hc)⟩
      rcases (by omega : t % 18 = 1 ∨ t % 18 = 5 ∨ t % 18 = 7 ∨ t % 18 = 11 ∨ t % 18 = 13 ∨ t % 18 = 17) with h | h | h | h | h | h
      · exact key 16 ((16 * t - 1) / 3) (by convert d4 using 1; ring) (by omega) (by omega) (by omega) (by omega)
      · exact key 8 ((8 * t - 1) / 3) (by convert d3 using 1; ring) (by omega) (by omega) (by omega) (by omega)
      · exact key 16 ((16 * t - 1) / 3) (by convert d4 using 1; ring) (by omega) (by omega) (by omega) (by omega)
      · exact key 8 ((8 * t - 1) / 3) (by convert d3 using 1; ring) (by omega) (by omega) (by omega) (by omega)
      · exact key 64 ((64 * t - 1) / 3) (by convert d6 using 1; ring) (by omega) (by omega) (by omega) (by omega)
      · exact key 32 ((32 * t - 1) / 3) (by convert d5 using 1; ring) (by omega) (by omega) (by omega) (by omega)
  rintro (_ | r)
  · exact ⟨1, one_row, dbl (by norm_num) one_row⟩
  · obtain ⟨t, h2, h3, ht⟩ := exists_odd r
    have d1 := dbl (by omega) ht; have d4 := dbl (by omega) (dbl (by omega) (dbl (by omega) d1))
    obtain ⟨j, hj, hm⟩ : ∃ j, 1 ≤ j ∧ InRow r (6 * j + 4) := by
      rcases (by omega : t % 3 = 1 ∨ t % 3 = 2) with h | h
      · exact ⟨(16 * t - 4) / 6, by omega, by convert d4 using 1; omega⟩
      · exact ⟨(2 * t - 4) / 6, by omega, by convert d1 using 1; omega⟩
    have a3 := dbl (by omega) (dbl (by omega) (odd_step (k := 2 * j + 1) (by omega) (by omega) (by convert hm using 1; ring)))
    have b2 := dbl (by omega) (dbl (by omega) hm)
    exact ⟨8 * j + 4, by convert a3 using 1; ring, odd_step (by omega) (by omega) (by convert b2 using 1; ring)⟩
