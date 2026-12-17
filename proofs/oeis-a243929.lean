import OMAStatements.S_oeis_a243929

open OMA.S_oeis_a243929

private def R (x : ℚ) : Prop := ∃ k, x ∈ seen 3 k

private lemma rp {x : ℚ} (h : R x) : R (x + 1) := h.elim fun n hn => ⟨n + 1, .inl (.inr ⟨x, hn, rfl⟩)⟩

private lemma ra {x : ℚ} (h : R x) (n : ℕ) : R (x + n) := by
  induction n with | zero => simpa using h | succ n ih => simpa [add_assoc] using rp ih

private lemma rz : R 0 := by simpa using ra (⟨1, .inr ⟨1, ⟨rfl, one_ne_zero⟩, div_one _⟩⟩ : R (-3)) 3

private lemma rs {x : ℚ} (h : R x) : R (-3 / x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using rz
  · exact h.elim fun n hn => ⟨n + 1, .inr ⟨x, ⟨hn, hx⟩, rfl⟩⟩

private lemma rt {x : ℚ} (h : R x) (q : ℤ) : R (x + q) := by
  have rb : ∀ {y}, R y → R (y - 1) := fun {y} hy => by
    rcases eq_or_ne y 0 with rfl | h0
    · simpa using rs (ra rz 3)
    rcases eq_or_ne y 1 with rfl | h1
    · simpa using rz
    rcases eq_or_ne y 2 with rfl | h2
    · norm_num; exact ⟨0, rfl⟩
    have h1' := sub_ne_zero.mpr h1; have h2' := sub_ne_zero.mpr h2
    have e1 : -(3 : ℚ) / y + 3 = 3 * (y - 1) / y := by field_simp; ring
    have e2 : -(3 : ℚ) / (3 * (y - 1) / y) + (2 : ℕ) = (y - 2) / (y - 1) := by push_cast; field_simp; ring
    convert rp (rs (ra (rs (e2 ▸ ra (rs (e1 ▸ ra (rs hy) 3)) 2)) 3)) using 1; field_simp; ring
  induction q using Int.induction_on with
  | zero => simpa using h
  | succ _ ih => convert rp ih using 1; push_cast; ring
  | pred _ ih => convert rb ih using 1; push_cast; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a243929.main := fun x => by
  have all : ∀ (b : ℕ) (a : ℤ), 0 < b → R (a / b) := fun b => by
    induction b using Nat.strong_induction_on with
    | _ b ih =>
      intro a hb
      have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
      obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg a (by omega : (b : ℤ) ≠ 0))
      have hlt := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < b)
      have e := Int.emod_add_mul_ediv a b
      rw [hr] at hlt e
      have hz : R ((r : ℚ) / b) := by
        rcases Nat.eq_zero_or_pos r with rfl | h0
        · simpa using rz
        · have hr' : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h0.ne'
          convert rs (ih r (by omega) (-(3 * b)) h0) using 1; push_cast; field_simp
      convert rt hz (a / b) using 1
      rw [show (a : ℚ) = r + b * (a / b : ℤ) by exact_mod_cast e.symm]; field_simp
  have h := all x.den x.num x.den_pos; rw [Rat.num_div_den] at h
  classical
  exact ⟨Nat.find h, ⟨Nat.find_spec h, fun _ => Nat.find_min' h⟩,
    fun _ hn => hn.unique ⟨Nat.find_spec h, fun _ => Nat.find_min' h⟩⟩
