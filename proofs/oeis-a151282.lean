import OMAStatements.S_oeis_a151282

open OMA.S_oeis_a151282 Finset
open scoped BigOperators
/-- A height offset turns the quadrant constraint into a one-dimensional prefix constraint. -/
private def T (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 0 + f 1
  | h + 1 => 2 * f h + f (h + 1) + f (h + 2)

private def B (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | h + 1 => 2 * ((h : ℤ) + 3) * f h - ((h : ℤ) + 1) * f (h + 2)

open Classical in
theorem OMA.solution : type_of% @OMA.S_oeis_a151282.main := by
  let G {n : ℕ} (h : ℤ) (w : Fin n → Fin 4) := ∀ j ≤ n, 0 ≤ h + (pos w j).1
  let ms (n : ℕ) (h : ℤ) : ℤ := ∑ w : Fin n → Fin 4, if G h w then 1 else 0
  have hdom {n : ℕ} (w : Fin n → Fin 4) (m : ℕ) : (pos w m).1 ≤ (pos w m).2 := by
    simp only [pos, Prod.fst_sum, Prod.snd_sum]
    exact sum_le_sum fun i _ => by
      split_ifs
      · generalize w i = t; fin_cases t <;> decide
      · rfl
  have hz (n : ℕ) : ms n 0 = a n := by
    rw [a, natCast_card_filter]
    refine sum_congr rfl fun w _ => ?_
    congr 1; apply propext
    exact ⟨fun h m hm => have x : 0 ≤ (pos w m).1 := by simpa using h m hm
        ⟨x, x.trans (hdom w m)⟩,
      fun h m hm => by simpa using (h m hm).1⟩
  have hst (n h : ℕ) : ms (n + 1) h = 2 * ms n ((h : ℤ) - 1) + ms n h + ms n ((h : ℤ) + 1) := by
    dsimp only [ms]
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 4)).sum_comp, Fintype.sum_prod_type]
    have hgc (d : Fin 4) (w : Fin n → Fin 4) : G h (Fin.cons d w) ↔ G (h + (step d).1) w :=
      ⟨fun g j hj => by simpa [pos, Fin.sum_univ_succ, add_assoc] using g (j + 1) (by omega),
       fun g j hj => by cases j with
         | zero => simpa [pos] using Int.natCast_nonneg h
         | succ j => simpa [pos, Fin.sum_univ_succ, add_assoc] using g j (by omega)⟩
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, hgc]
    change (∑ d : Fin 4, ms n ((h : ℤ) + (step d).1)) = _
    rw [Fin.sum_univ_four]; simp [step, sub_eq_add_neg]; ring
  have hneg (n : ℕ) : ms n (-1) = 0 := sum_eq_zero fun w _ => by
    have : ¬ G (-1) w := fun g => by have := g 0 (Nat.zero_le _); simp [pos] at this
    simp [this]
  have hev (n h : ℕ) : ms (n + 1) h = T (fun j => ms n j) h := by
    rw [hst]; cases h with | zero => simp [T, hneg] | succ h => simp [T, Nat.cast_succ]
  let fl (n h : ℕ) : ℤ := 4 * ms n h - ms (n + 1) h
  have hfs (n : ℕ) : fl (n + 1) = T (fl n) := funext fun h => by
    change 4 * ms (n + 1) h - ms (n + 1 + 1) h = _; rw [hev n h, hev (n + 1) h]; cases h <;> simp [T, fl] <;> ring
  have hf0 (h : ℕ) : fl 0 h = if h = 0 then 2 else 0 := by
    dsimp only [fl]; rw [hev]
    have hmb (x : ℤ) (hx : 0 ≤ x) : ms 0 x = 1 := by simp [ms, G, pos, hx]
    cases h <;> simp (disch := positivity) [T, hmb] <;> norm_num
  have hlad : ∀ (n h : ℕ), ((n : ℤ) + 4) * fl (n + 2) h - (2 * (n : ℤ) + 5) * fl (n + 1) h - 7 * ((n : ℤ) + 1) * fl n h =
      B (fl (n + 1)) h := by
    intro n; induction n with
    | zero =>
      intro h; rw [hfs 1, hfs 0]
      match h with | 0 | 1 | 2 => norm_num [T, B, hf0] | j + 3 => simp [T, B, hf0]
    | succ n ih =>
      intro h
      have x := congrArg (fun f => T f h) (funext ih)
      change T _ h = T (B (fl (n + 1))) h at x
      have hlin (f g k : ℕ → ℤ) (a b c : ℤ) : T (fun i => a * f i - b * g i - c * k i) h = a * T f h - b * T g h - c * T k h := by
        cases h <;> simp [T] <;> ring
      rw [hlin, ← hfs, ← hfs, ← hfs] at x
      have y : B (T (fl (n + 1))) h = T (B (fl (n + 1))) h + T (T (fl (n + 1))) h - 2 * T (fl (n + 1)) h - 7 * fl (n + 1) h := by
        rcases h with _ | _ | k <;> simp [B, T, Nat.cast_add] <;> ring
      simp only [← hfs] at y; push_cast; linear_combination x - y
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e := hlad m 0
  simp only [B, fl, Nat.cast_zero, hz] at e
  simp only [Nat.add_sub_cancel, show ∀ t : ℕ, t + 3 - 2 = t + 1 by omega, show ∀ t : ℕ, t + 3 - 1 = t + 2 by omega]
  push_cast; linear_combination -e
