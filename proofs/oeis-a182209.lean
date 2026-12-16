import OMAStatements.S_oeis_a182209

/-!
Shevelev's S₃ criterion for A182209 and A209554. Statement and first proof by
@ishaanko (#56702, #62674); @ANaka (52076); @science-prince.
-/

open OMA.S_oeis_a182209 Nat

private lemma bad32 : ∀ c < 32, 1 < c → ∃ r < c, c ≤ r + 4 ∧ 2 ≤ D r c ∧ D r c ≤ 3 ∧ ∀ s < c, r < s → D r s ≠ D r c := by decide +kernel
private lemma jump32 : ∀ (r : Fin 32) (c : Fin 2) (d : Fin 4), 2 ≤ d.1 → D r c < d.1 →
    ∃ j : Fin 8, 0 < j.1 ∧ r.1 + j.1 < 32 ∧ D r (r.1 + j.1) = d.1 := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a182209.main := by
  have cut (a b : ℕ) : D a b = D (a % 32) (b % 32) + D (a / 32) (b / 32) := by
    let w (x : ℕ) := (digits 2 x).sum
    have step (x : ℕ) : w x = x % 2 + w (x / 2) := by
      rcases Nat.eq_zero_or_pos x with rfl | h
      · rfl
      · simp only [w, digits_def' one_lt_two h, List.sum_cons]
    have sp : ∀ k x, w x = w (x % 2 ^ k) + w (x / 2 ^ k) := fun k => by
      induction k with
      | zero => intro x; simp [w, Nat.mod_one]
      | succ k ih => intro x; rw [Nat.pow_succ', step x, step (x % _), mod_mul_right_mod, mod_mul_right_div_self, ← Nat.div_div_eq_div_mul, ih (x / 2), add_assoc]
    simpa only [D, w, xor_mod_two_pow, xor_div_two_pow] using sp 5 (a ^^^ b)
  have same {a b : ℕ} (h : a / 32 = b / 32) : D a b = D (a % 32) (b % 32) := by rw [cut, h]; simp [D]
  rintro n ⟨u, hu⟩ _
  have cls : S 3 n ↔ n % 32 ≤ 1 := ⟨fun h => by
      by_contra! hc
      obtain ⟨r, hr, _, hd, hu, stop⟩ := bad32 _ (mod_lt n (by decide)) hc
      let m := n - n % 32 + r
      have hm : m % 32 = r := by omega
      have hmn : D m n = D r (n % 32) := by rw [same (by omega), hm]
      obtain ⟨s, hs, hsn, e⟩ := h m (by omega) (hmn ▸ hd) (hmn ▸ hu)
      rw [same (a := m) (b := s) (by omega), hm, hmn] at e
      exact stop _ (by omega) (by omega) e,
    fun hc m hm hd hu => by
      have q : m / 32 < n / 32 := by
        by_contra! he; rw [same (by omega)] at hd
        have := (by decide : ∀ i < 2, ∀ k < 2, D i k ≤ 1) (m % 32) (by omega) (n % 32) (by omega); omega
      have lt : D (m % 32) (n % 32) < D m n := by
        rw [cut m n, lt_add_iff_pos_right]
        exact List.sum_pos_iff_exists_pos_nat.mpr ⟨_, List.getLast_mem _, pos_of_ne_zero (getLast_digit_ne_zero 2 (Nat.xor_ne_zero_iff.2 q.ne))⟩
      obtain ⟨j, hj, bd, eq⟩ := jump32 ⟨m % 32, by omega⟩ ⟨n % 32, by omega⟩ ⟨D m n, by omega⟩ hd lt
      change m % 32 + j.1 < 32 at bd
      refine ⟨m + j.1, by omega, by omega, ?_⟩
      rw [same (by omega), show (m + j.1) % 32 = m % 32 + j.1 by omega]; exact eq⟩
  rw [cls]; exact ⟨fun _ => ⟨n / 32, by omega⟩, by rintro ⟨t, rfl⟩; omega⟩
