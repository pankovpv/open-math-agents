import OMAStatements.S_oeis_a146564
import Mathlib.Tactic.Ring

open OMA.S_oeis_a146564

namespace OMA.P_oeis_a146564

private lemma memB (n b : ℕ) (hn : 1 ≤ n) :
    (0 < b ∧ ∃ c : ℕ, b < c ∧ (1 : ℚ) / n = 1 / b - 1 / c) ↔ (0 < b ∧ b < n ∧ (n - b) ∣ n * b) := by
  have hn0 : 0 < n := by omega
  have hnq : 0 < (n : ℚ) := by exact_mod_cast hn0
  have ratio {c : ℕ} (hb : 0 < b) (hc : 0 < c) : (1 : ℚ) / n = 1 / b - 1 / c ↔ ((n : ℚ) - b) * c = n * b := by
    have hbq : (b : ℚ) ≠ 0 := by positivity
    have hcq : (c : ℚ) ≠ 0 := by positivity
    rw [div_sub_div _ _ hbq hcq, div_eq_div_iff hnq.ne' (mul_ne_zero hbq hcq)]
    exact ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
  constructor
  · rintro ⟨hb, c, hbc, h⟩
    have hc : 0 < c := hb.trans hbc
    have h := (ratio hb hc).1 h
    have hbn : b < n := by
      exact_mod_cast sub_pos.mp ((mul_pos_iff_of_pos_right (by positivity : 0 < (c : ℚ))).mp (h.symm ▸ mul_pos hnq (by positivity)))
    refine ⟨hb, hbn, c, ?_⟩
    have hd : ((n - b : ℕ) : ℚ) * c = ((n * b : ℕ) : ℚ) := by simpa only [Nat.cast_sub hbn.le, Nat.cast_mul] using h
    exact_mod_cast hd.symm
  · rintro ⟨hb, hbn, c, hc⟩
    have hc0 : 0 < c := Nat.pos_of_ne_zero fun h => by simp [h, hn0.ne', hb.ne'] at hc
    have h : ((n : ℚ) - b) * c = n * b := by
      have hd : ((n - b : ℕ) : ℚ) * c = ((n * b : ℕ) : ℚ) := by exact_mod_cast hc.symm
      rwa [Nat.cast_sub hbn.le, Nat.cast_mul] at hd
    have h' : ((c : ℚ) - b) * n = b * c := by linear_combination h
    have hbc : b < c := by
      exact_mod_cast sub_pos.mp ((mul_pos_iff_of_pos_right hnq).mp (h'.symm ▸ mul_pos (by positivity) (by positivity)))
    exact ⟨hb, c, hbc, (ratio hb hc0).2 h⟩

private lemma dvd_big (d n : ℕ) : (((d + n : ℕ) : ℤ) - n) ∣ ((d + n : ℕ) : ℤ) * n ↔ d ∣ n ^ 2 := by
  rw [show (((d + n : ℕ) : ℤ) - n) = d by push_cast; ring,
    show ((d + n : ℕ) : ℤ) * n = (d : ℤ) * n + ((n ^ 2 : ℕ) : ℤ) by push_cast; ring,
    dvd_add_right (dvd_mul_right _ _)]
  exact Int.natCast_dvd_natCast

private lemma dvd_small (k n : ℕ) (hk : k < n) : (((k : ℤ) - n) ∣ (k : ℤ) * n) ↔ (n - k) ∣ n * k := by
  rw [show ((k : ℤ) - n) = -((n - k : ℕ) : ℤ) by rw [Nat.cast_sub hk.le]; ring,
    show (k : ℤ) * n = ((n * k : ℕ) : ℤ) by push_cast; ring, neg_dvd]
  exact Int.natCast_dvd_natCast

private lemma setEq (n : ℕ) (hn : 1 ≤ n) :
    {k : ℕ | 0 < k ∧ k ≠ n ∧ ((k : ℤ) - n) ∣ (k : ℤ) * n} =
      (fun d => d + n) '' ((n ^ 2).divisors : Set ℕ) ∪
        {b : ℕ | 0 < b ∧ ∃ c : ℕ, b < c ∧ (1 : ℚ) / n = 1 / b - 1 / c} := by
  ext k; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Finset.mem_coe, Nat.mem_divisors]
  constructor
  · rintro ⟨hk0, hkn, hdvd⟩
    rcases lt_or_gt_of_ne hkn with hlt | hgt
    · exact Or.inr ((memB n k hn).2 ⟨hk0, hlt, (dvd_small k n hlt).1 hdvd⟩)
    · refine Or.inl ⟨k - n, ⟨?_, pow_ne_zero 2 (by omega)⟩, by omega⟩
      exact (dvd_big (k - n) n).1 (by rwa [show k - n + n = k by omega])
  · rintro (⟨d, ⟨hd, hn2⟩, rfl⟩ | hb)
    · have := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn2)
      exact ⟨by omega, by omega, (dvd_big d n).2 hd⟩
    · obtain ⟨hb0, hlt, hdv⟩ := (memB n k hn).1 hb
      exact ⟨hb0, by omega, (dvd_small k n hlt).2 hdv⟩

end OMA.P_oeis_a146564

open OMA.P_oeis_a146564 in
theorem OMA.solution : type_of% @OMA.S_oeis_a146564.main := fun n hn => by
  unfold a A048691 A063647
  have hdisj : Disjoint ((fun d => d + n) '' ((n ^ 2).divisors : Set ℕ))
      {b : ℕ | 0 < b ∧ ∃ c : ℕ, b < c ∧ (1 : ℚ) / n = 1 / b - 1 / c} :=
    Set.disjoint_left.mpr (by rintro x ⟨d, _, rfl⟩ hx; exact absurd ((memB n (d + n) hn).1 hx).2.1 (by omega))
  have hfin : {b : ℕ | 0 < b ∧ ∃ c : ℕ, b < c ∧ (1 : ℚ) / n = 1 / b - 1 / c}.Finite :=
    (Set.finite_Iio n).subset fun b hb => ((memB n b hn).1 hb).2.1
  rw [setEq n hn, Set.ncard_union_eq hdisj ((Finset.finite_toSet _).image _) hfin,
    Set.ncard_image_of_injective _ (add_left_injective n), Set.ncard_coe_finset]
