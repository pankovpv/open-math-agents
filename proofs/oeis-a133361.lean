import OMAStatements.S_oeis_a133361

open OMA.S_oeis_a133361 Filter Topology

theorem OMA.solution : type_of% @OMA.S_oeis_a133361.main := by
  let G (k m : ℕ) := 2 * 10 ^ k ≤ m ∧ m < 10 ^ (k + 1) ∧ 1 ≤ m % 10 ∧ m % 10 ≤ 8
  have step {k m : ℕ} (h : G k m) : G (k + 1) (reverse (9 * m)) := by
    obtain ⟨hm, hm', hr, hr'⟩ := h
    let t := 9 * m; let p := 10 ^ (k + 1)
    have ht : p ≤ t := by dsimp [p, t]; rw [pow_succ]; omega
    have ht' : t < 9 * p := by dsimp [t, p]; omega
    have hlen : (Nat.digits 10 t).length = k + 2 := by
      have := (Nat.lt_digits_length_iff (by decide : 1 < 10) t).2 ht
      have := (Nat.digits_length_le_iff (k := k + 2) (by decide : 1 < 10) t).2
        (by change t < 10 ^ ((k + 1) + 1); rw [pow_succ]; change t < p * 10; omega)
      omega
    obtain ⟨u, l, hd⟩ : ∃ u l, Nat.digits 10 t = u :: l := by cases he : Nat.digits 10 t with | nil => simp [he] at hlen | cons u l => exact ⟨u, l, rfl⟩
    have hu : 2 ≤ u := by
      have hue : u = t % 10 := by simpa [hd] using Nat.head!_digits (n := t) (by decide : 10 ≠ 1)
      rw [hue, Nat.mul_mod 9 m 10]; generalize m % 10 = r at hr hr' ⊢; interval_cases r <;> decide
    have hp : 0 < p := by positivity
    have hlead : t / p < 9 := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [Nat.mul_comm] using ht')
    have hend : reverse t % 10 = t / p := by
      have hm0 : t / 10 ^ (k + 1) < 10 := hlead.trans (by decide)
      rw [reverse, Nat.ofDigits_mod_eq_head!, List.head!_eq_getElem!, List.getElem!_eq_getElem?_getD,
        List.getElem?_reverse' (by omega : 0 + (k + 1) + 1 = (Nat.digits 10 t).length)]
      change ((Nat.digits 10 t)[k + 1]?).getD 0 % 10 = _
      rw [← List.getD_eq_getElem?_getD, Nat.getD_digits _ _ (by decide), Nat.mod_eq_of_lt hm0, Nat.mod_eq_of_lt hm0]
    refine ⟨?_, ?_, by rw [hend]; exact ⟨(Nat.le_div_iff_mul_le hp).2 (by simpa using ht), by omega⟩⟩
    · rw [reverse, hd, Nat.ofDigits_reverse_cons, show l.length = k + 1 by simpa [hd] using hlen]
      have := Nat.mul_le_mul_left p hu; change 2 * p ≤ _ + p * u; omega
    · simpa [reverse, hlen] using Nat.ofDigits_lt_base_pow_length (l := (Nat.digits 10 t).reverse) (by decide : 1 < 10)
        fun x hx => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hx)
  have bds {n : ℕ} (hn : 4 ≤ n) : 10 ^ (n - 2) ≤ a n ∧ a n ≤ 10 ^ n := by
    have terms (j : ℕ) : G (j + 2) (a (j + 4)) := by induction j with | zero => dsimp [G]; decide | succ j ih => exact step ih
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn; obtain ⟨hl, hu, _, _⟩ := terms j
    exact ⟨by simp only [show j + 4 - 2 = j + 2 by omega]; omega, hu.le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have hlo : Tendsto (fun n : ℕ => (10 : ℝ) ^ (1 - 2 * (n : ℝ)⁻¹)) atTop (𝓝 10) := by
    have he : Tendsto (fun n : ℕ => (1 : ℝ) - 2 * (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
    simpa [Function.comp_def] using ((Real.continuous_const_rpow (a := (10 : ℝ)) (by norm_num)).tendsto 1).comp he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hcast : (10 : ℝ) ^ (n - 2) ≤ a n := by exact_mod_cast (bds hn).1
    calc (10 : ℝ) ^ (1 - 2 * (n : ℝ)⁻¹) = ((10 : ℝ) ^ (n - 2)) ^ (1 / (n : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]; congr 1
          rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; field_simp [hn0]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hcast (by positivity)
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hcast : (a n : ℝ) ≤ (10 : ℝ) ^ n := by exact_mod_cast (bds hn).2
    exact (Real.rpow_le_rpow (by positivity) hcast (by positivity)).trans_eq
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]; simp [hn0])
