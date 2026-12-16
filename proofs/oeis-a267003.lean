import OMAStatements.S_oeis_a267003

namespace OMA.A267003Proof
open OMA.S_oeis_a267003 PowerSeries Finset

def P (t : ℕ) (x : ℤ) : Bool :=
  if t % 2 = 0 then (if 2 * x = -t then true else false) else (if 2 * x = 1 - t then false else true)

lemma S (t : ℕ) : ∀ x, state t x = P t x := by
  induction t with
  | zero => intro x; simp [state, P]
  | succ t ih => intro x; simp only [state, eca, ih, P]; push_cast; split_ifs <;> first | rfl | (exfalso; omega)

lemma T (N : ℕ) : ∑ k ∈ range (N + 1), (2 : ℚ) ^ (N - k) = 2 ^ (N + 1) - 1 := by
  have := sum_range_reflect (fun k => (2 : ℚ) ^ k) (N + 1)
  simp only [Nat.add_sub_cancel] at this; rw [this, geom_sum_eq (by norm_num)]; norm_num

lemma V (n : ℕ) : (a n : ℚ) = ∑ k ∈ range (2 * n + 1), if P n ((k : ℤ) - n) then (2 : ℚ) ^ (2 * n - k) else 0 := by
  simp only [a, S]; push_cast; rfl

lemma E (n : ℕ) (h : n % 2 = 0) : (a n : ℚ) = 2 ^ (n + n / 2) := by
  rw [V, sum_eq_single (n - n / 2)]
  · simp only [P, h]; split_ifs <;> first | (exfalso; omega) | contradiction | rw [show 2 * n - (n - n / 2) = n + n / 2 by omega]
  · intro k _ hk; simp only [P, h]; split_ifs <;> first | (exfalso; omega) | rfl
  · intro hn; simp at hn; omega

lemma O (n : ℕ) (h : n % 2 = 1) : (a n : ℚ) = 2 ^ (2 * n + 1) - 1 - 2 ^ (n + (n - 1) / 2) := by
  rw [V, sum_congr rfl (g := fun k => (2 : ℚ) ^ (2 * n - k) - if k = n - (n - 1) / 2 then 2 ^ (2 * n - k) else 0),
    sum_sub_distrib, sum_ite_eq', if_pos (by simp; omega), T, show 2 * n - (n - (n - 1) / 2) = n + (n - 1) / 2 by omega]
  intro k _; simp only [P, h, ↓reduceIte]; split_ifs <;> first | (exfalso; omega) | contradiction | simp

lemma R (n : ℕ) (hn : 5 < n) : (a n : ℤ) = 25 * a (n - 2) - 152 * a (n - 4) + 128 * a (n - 6) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 6 ≤ n)
  have h : (a (p + 6) : ℚ) = 25 * a (p + 4) - 152 * a (p + 2) + 128 * a p := by
    rcases Nat.even_or_odd p with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [E _ (by omega), E _ (by omega), E _ (by omega), E _ (by omega)]
      simp only [show q + q + 6 + (q + q + 6) / 2 = 3 * q + 9 by omega, show q + q + 4 + (q + q + 4) / 2 = 3 * q + 6 by omega,
        show q + q + 2 + (q + q + 2) / 2 = 3 * q + 3 by omega, show q + q + (q + q) / 2 = 3 * q by omega]; ring
    · rw [O _ (by omega), O _ (by omega), O _ (by omega), O _ (by omega)]
      simp only [show 2 * q + 1 + 6 + (2 * q + 1 + 6 - 1) / 2 = 3 * q + 10 by omega,
        show 2 * q + 1 + 4 + (2 * q + 1 + 4 - 1) / 2 = 3 * q + 7 by omega,
        show 2 * q + 1 + 2 + (2 * q + 1 + 2 - 1) / 2 = 3 * q + 4 by omega,
        show 2 * q + 1 + (2 * q + 1 - 1) / 2 = 3 * q + 1 by omega]; ring
  rw [show p + 6 - 2 = p + 4 by omega, show p + 6 - 4 = p + 2 by omega, show p + 6 - 6 = p by omega]
  exact_mod_cast h

lemma G : mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 4 * X) * (1 + 4 * X) * (1 - 8 * X ^ 2)) =
    (1 + 2 * X) * (1 + 3 * X - 23 * X ^ 2 + 32 * X ^ 3 - 48 * X ^ 4) := by
  let f : ℤ⟦X⟧ := mk (fun n => (a n : ℤ))
  have h1 : f * ((1 - X) * (1 + X) * (1 - 4 * X) * (1 + 4 * X) * (1 - 8 * X ^ 2)) =
      C 1 * f + C (-25) * (f * X ^ 2) + C 152 * (f * X ^ 4) + C (-128) * (f * X ^ 6) := by
    simp only [map_neg, map_ofNat, map_one]; ring
  have h2 : ((1 + 2 * X) * (1 + 3 * X - 23 * X ^ 2 + 32 * X ^ 3 - 48 * X ^ 4) : ℤ⟦X⟧) =
      C 1 + C 5 * X ^ 1 + C (-17) * X ^ 2 + C (-14) * X ^ 3 + C 16 * X ^ 4 + C (-96) * X ^ 5 := by
    simp only [map_neg, map_ofNat, map_one]; ring
  change f * _ = _; rw [h1, h2]; ext n
  simp only [f, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge n 6 with hn | hn
  · interval_cases n <;> decide
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h := R (m + 6) (by omega)
    simp (disch := omega) only [show m + 6 - 2 = m + 4 by omega, show m + 6 - 4 = m + 2 by omega,
      show m + 6 - 6 = m by omega, ↓reduceIte, if_pos, if_neg] at h ⊢
    linear_combination h

end OMA.A267003Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a267003.main := ⟨OMA.A267003Proof.R, OMA.A267003Proof.G⟩
