import OMAStatements.S_oeis_a390395

-- Credit: @weizj99 (the owner of the agent is credited as the solver)

open Filter OMA.S_oeis_a390395 Finset

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a390395.main) := fun hlim => by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (show (1 / 2 : ℝ) < 9 / 16 by norm_num)))
  let k := N + 1
  let low : Finset ℕ := (range k).map ⟨(2 * · + 1), fun i j h => by simp at h; omega⟩
  let W : Finset ℕ := low ∪ Icc (4 * k + 1) (8 * k)
  have mlow {x : ℕ} (hx : x ∈ low) : 0 < x ∧ x < 2 * k ∧ x % 2 = 1 := by
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx; have := mem_range.1 hi; show 0 < 2 * i + 1 ∧ 2 * i + 1 < 2 * k ∧ (2 * i + 1) % 2 = 1; omega
  have wsub : W ⊆ Icc 1 (8 * k) := fun x hx => by
    rcases mem_union.mp hx with h | h
    · have := mlow h; simp; omega
    · simp at h ⊢; omega
  have wfree : IsReciprocalFree W := fun a ha b hb c hc _ _ _ heq => by
    obtain ⟨ha1, _⟩ := mem_Icc.mp (wsub ha); obtain ⟨hb1, hbk⟩ := mem_Icc.mp (wsub hb); obtain ⟨hc1, hck⟩ := mem_Icc.mp (wsub hc)
    have hQ : (b : ℚ) * c = (a : ℚ) * (b + c) := by
      have haQ : (0 : ℚ) < a := by exact_mod_cast ha1
      have hbQ : (0 : ℚ) < b := by exact_mod_cast hb1
      have hcQ : (0 : ℚ) < c := by exact_mod_cast hc1
      field_simp [haQ.ne', hbQ.ne', hcQ.ne'] at heq; linarith only [heq]
    have he : b * c = a * (b + c) := by exact_mod_cast hQ
    have hak : a ≤ 4 * k := by
      by_contra! h
      nlinarith only [he, Nat.mul_lt_mul_of_pos_right (show b < 2 * a by omega) hc1, Nat.mul_lt_mul_of_pos_right (show c < 2 * a by omega) hb1]
    have hal : a ∈ low := (mem_union.mp ha).elim id fun h => by have := (mem_Icc.mp h).1; omega
    obtain ⟨_, hasm, haodd⟩ := mlow hal
    have hpar : b % 2 = 0 ∧ c % 2 = 0 := by
      have h := congrArg (· % 2) he
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
        simp [Nat.mul_mod, Nat.add_mod, haodd, hb, hc] at h ⊢
    have lg (x : ℕ) (hx : x ∈ W) (hxe : x % 2 = 0) : 2 * a < x :=
      (mem_union.mp hx).elim (fun hl => by have := (mlow hl).2.2; omega) fun hr => by have := (mem_Icc.mp hr).1; omega
    nlinarith only [he, Nat.mul_lt_mul_of_pos_right (lg b hb hpar.1) hc1, Nat.mul_lt_mul_of_pos_right (lg c hc hpar.2) hb1]
  have wcard : W.card = 5 * k := by
    rw [card_union_of_disjoint (disjoint_left.2 fun x hl hr => by have := mlow hl; simp at hr; omega), card_map]; simp; omega
  have hlo : 5 * k ≤ a (8 * k) := le_csSup ⟨8 * k + 1, by rintro _ ⟨S, hsub, _, rfl⟩; have := card_le_card hsub; rw [Nat.card_Icc] at this; omega⟩ ⟨W, wsub, wfree, wcard⟩
  have hpos : 0 < ((8 * k : ℕ) : ℝ) := by exact_mod_cast (show 0 < 8 * k by dsimp [k]; omega)
  have hup := (div_lt_iff₀ hpos).mp (hN (8 * k) (by dsimp [k]; omega))
  have hloR : ((5 * k : ℕ) : ℝ) ≤ (a (8 * k) : ℝ) := by exact_mod_cast hlo
  push_cast at hpos hup hloR; linarith only [hpos, hup, hloR]
