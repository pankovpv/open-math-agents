import OMAStatements.S_oeis_a096969

open OMA.S_oeis_a096969 Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a096969.main) := by
  rintro ⟨c, hc, _, ht⟩
  let L (n : ℕ) := Real.logb (n.factorial : ℝ) (a n)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually_const_lt (show (1 : ℝ) / 14 < c by linarith))
  let m := max N (2 ^ 192)
  have hm : 2 ^ 192 ≤ m := le_max_right _ _
  have hNm : N ≤ m := le_max_left _ _
  have hsum (k : ℕ) : L m + (k : ℝ) / 14 ≤ L (m + k) := by
    induction k with
    | zero => simp
    | succ k ih => have := hN (m + k) (by omega); rw [Nat.cast_succ]; change L m + ((k : ℝ) + 1) / 14 ≤ L (m + k + 1); linarith
  have hlow := hsum m; rw [← two_mul] at hlow
  have hnonneg : 0 ≤ L m := div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  have hmpos : 0 < m := lt_of_lt_of_le (by positivity : 0 < 2 ^ 192) hm
  have hu : L (2 * m) ≤ (m : ℝ) / 16 := by
    by_cases hz : a (2 * m) = 0
    · rw [show L (2 * m) = Real.logb ((2 * m).factorial : ℝ) (a (2 * m)) from rfl, hz, Nat.cast_zero, Real.logb_zero]; positivity
    have hcb : a (2 * m) ≤ 2 ^ (3 * (2 * m) ^ 2) := by
      classical
      let n := 2 * m
      let move (p : Fin n × Fin n) (d : Fin 4) : ℕ × ℕ :=
        match d.1 with | 0 => (p.1.1, p.2.1 + 1) | 1 => (p.1.1, p.2.1 - 1) | 2 => (p.1.1 + 1, p.2.1) | _ => (p.1.1 - 1, p.2.1)
      let P := {f : Fin (n ^ 2) ≃ Fin n × Fin n // ∀ i j : Fin (n ^ 2), j.1 = i.1 + 1 → GridAdj n (f i) (f j)}
      have steps (f : P) (i : Fin (n ^ 2)) : ∃ d, ∀ j : Fin (n ^ 2), j.1 = i.1 + 1 → move (f.1 i) d = ((f.1 j).1.1, (f.1 j).2.1) := by
        by_cases h : i.1 + 1 < n ^ 2
        · let j : Fin (n ^ 2) := ⟨i.1 + 1, h⟩
          have hd : ∃ d, move (f.1 i) d = ((f.1 j).1.1, (f.1 j).2.1) := by
            rcases f.2 i j rfl with ⟨he, hs | hs⟩ | ⟨he, hs | hs⟩
            · exact ⟨0, Prod.ext (congrArg Fin.val he) hs⟩
            · exact ⟨1, Prod.ext (congrArg Fin.val he) (by change (f.1 i).2.1 - 1 = (f.1 j).2.1; omega)⟩
            · exact ⟨2, Prod.ext hs (congrArg Fin.val he)⟩
            · exact ⟨3, Prod.ext (by change (f.1 i).1.1 - 1 = (f.1 j).1.1; omega) (congrArg Fin.val he)⟩
          obtain ⟨d, hd⟩ := hd; exact ⟨d, fun k hk => (Fin.ext hk : k = j) ▸ hd⟩
        · exact ⟨0, fun j hj => (h (hj ▸ j.2)).elim⟩
      choose dir hdir using steps
      let st : Fin (n ^ 2) := ⟨0, by positivity⟩
      have hinj : Function.Injective (fun f : P => (f.1 st, dir f)) := fun f g he => Subtype.ext <| Equiv.ext fun ⟨k, hk⟩ => by
        induction k with
        | zero => exact congrArg Prod.fst he
        | succ k ih =>
          let i : Fin (n ^ 2) := ⟨k, by omega⟩; let j : Fin (n ^ 2) := ⟨k + 1, hk⟩
          have hd : dir f = dir g := congrArg Prod.snd he
          have hf := hdir f i j rfl; rw [ih i.2, hd] at hf
          have eqv := hf.symm.trans (hdir g i j rfl)
          exact Prod.ext (Fin.ext (congrArg Prod.fst eqv)) (Fin.ext (congrArg Prod.snd eqv))
      calc a n ≤ n ^ 2 * 4 ^ (n ^ 2) := by
            simpa [a, P, sq, Fintype.card_prod, Fintype.card_fun, Nat.mul_assoc] using Fintype.card_le_of_injective _ hinj
        _ ≤ 2 ^ (n ^ 2) * 4 ^ (n ^ 2) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
        _ = 2 ^ (3 * n ^ 2) := by rw [← mul_pow, pow_mul]; norm_num
    have hfb : 2 ^ (192 * m) ≤ (2 * m).factorial :=
      calc 2 ^ (192 * m) = (2 ^ 192) ^ m := pow_mul _ _ _
        _ ≤ (m + 1) ^ m := Nat.pow_le_pow_left (by omega) _
        _ ≤ m.factorial * (m + 1) ^ m := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
        _ ≤ (2 * m).factorial := by rw [two_mul]; exact Nat.factorial_mul_pow_le_factorial
    have hnum := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz : (0 : ℝ) < a (2 * m)) (by exact_mod_cast hcb : (a (2 * m) : ℝ) ≤ 2 ^ (3 * (2 * m) ^ 2))
    have hden := Real.log_le_log (by positivity) (by exact_mod_cast hfb : (2 : ℝ) ^ (192 * m) ≤ ((2 * m).factorial : ℝ))
    rw [Real.log_pow] at hnum hden; push_cast at hnum hden
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hmp : 0 < (m : ℝ) := by exact_mod_cast hmpos
    rw [show L (2 * m) = Real.log (a (2 * m)) / Real.log ((2 * m).factorial : ℝ) from rfl,
      div_le_iff₀ (lt_of_lt_of_le (by positivity) hden)]
    calc Real.log (a (2 * m)) ≤ 3 * (2 * (m : ℝ)) ^ 2 * Real.log 2 := hnum
      _ = (m : ℝ) / 16 * (192 * m * Real.log 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
  have : 0 < (m : ℝ) := by exact_mod_cast hmpos
  linarith
