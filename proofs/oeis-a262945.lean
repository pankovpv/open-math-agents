import OMAStatements.S_oeis_a262945
import Mathlib

open OMA.S_oeis_a262945

private def tri (k : ℕ) : ℕ := k * (k + 1) / 2
private def pen (k : ℕ) : ℕ := k * (3 * k - 1) / 2

private def bs (f : ℕ → ℕ) (r lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | fuel + 1 => if f ((lo + hi) / 2) ≤ r then bs f r ((lo + hi) / 2) hi fuel else bs f r lo ((lo + hi) / 2) fuel

private def gap (f : ℕ → ℕ) (r : ℕ) : Bool :=
  let m := bs f r 0 1024 12; decide (f m < r) && decide (r < f (m + 1))

private lemma z6 : ((List.range 23).all fun x => (List.range 357).all fun y =>
    !(decide (x ^ 4 + 2 * y ^ 2 ≤ 254702)) || (x == 21 && y == 28) ||
      (gap tri (254702 - x ^ 4 - 2 * y ^ 2) && gap pen (254702 - x ^ 4 - 2 * y ^ 2))) = true := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a262945.main) := fun h => by
  have z4 (f : ℕ → ℕ) (hf : Monotone f) (r : ℕ) (hg : gap f r = true) (k : ℕ) : f k ≠ r := by
    simp only [gap, Bool.and_eq_true, decide_eq_true_eq] at hg
    intro hk; rcases Nat.lt_or_ge (bs f r 0 1024 12) k with hlt | hge
    · have := hf (show bs f r 0 1024 12 + 1 ≤ k from hlt); omega
    · have := hf hge; omega
  have z8 : {t : ℕ × ℕ | P 254702 t.1 t.2} = {(21, 28)} := by
    ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    refine ⟨fun ⟨k, hk⟩ => ?_, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ ⟨342, Or.inl (by norm_num)⟩⟩
    have hle : x ^ 4 + 2 * y ^ 2 ≤ 254702 := by rcases hk with hk | hk <;> omega
    have hx : x < 23 := by by_contra! hx; have := Nat.pow_le_pow_left hx 4; omega
    have hy : y < 357 := by by_contra! hy; have := Nat.pow_le_pow_left hy 2; omega
    by_contra hne
    have h2 := (List.all_eq_true.mp (List.all_eq_true.mp z6 x (List.mem_range.mpr hx)) y (List.mem_range.mpr hy))
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true, beq_iff_eq] at h2
    rcases h2 with (h2 | h2) | ⟨ht, hp⟩
    · exact absurd hle h2
    · exact absurd h2 hne
    · rcases hk with hk | hk
      · exact z4 tri (fun _ _ h => Nat.div_le_div_right (Nat.mul_le_mul h (Nat.add_le_add_right h 1))) _ ht k (by unfold tri; omega)
      · exact z4 pen (fun _ _ h => Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right (Nat.mul_le_mul_left 3 h) 1))) _ hp k (by unfold pen; omega)
  have hmem := (h 254702).2 (by unfold a; rw [z8, Set.ncard_singleton])
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; omega
