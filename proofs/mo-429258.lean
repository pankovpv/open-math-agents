import OMAStatements.S_mo_429258

theorem OMA.solution : type_of% @OMA.S_mo_429258.main := by
  intro h
  have h1 : Irrational (1 : ℝ) := by
    apply h 1
    intro n
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    let N : ℕ := n.factorial + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    let bucket : Fin (N + 1) → Fin N := fun k =>
      ⟨⌊(N : ℝ) * Int.fract ((k.1 : ℝ) * Real.pi)⌋₊, by
        have hlt : (N : ℝ) * Int.fract ((k.1 : ℝ) * Real.pi) < (N : ℝ) := by
          have hf := Int.fract_lt_one ((k.1 : ℝ) * Real.pi)
          nlinarith
        exact (Nat.floor_lt (by positivity)).mpr hlt⟩
    obtain ⟨i, j, hij, hbij⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket (by simp)
    have hval : ⌊(N : ℝ) * Int.fract ((i.1 : ℝ) * Real.pi)⌋₊ =
        ⌊(N : ℝ) * Int.fract ((j.1 : ℝ) * Real.pi)⌋₊ :=
      congr_arg Fin.val hbij
    let fi : ℝ := Int.fract ((i.1 : ℝ) * Real.pi)
    let fj : ℝ := Int.fract ((j.1 : ℝ) * Real.pi)
    have hne_f : fi ≠ fj := by
      intro heq
      have hsub : ((i.1 : ℤ) - (j.1 : ℤ) : ℝ) * Real.pi =
          ((⌊(i.1 : ℝ) * Real.pi⌋ - ⌊(j.1 : ℝ) * Real.pi⌋ : ℤ) : ℝ) := by
        have hi := Int.fract_add_floor ((i.1 : ℝ) * Real.pi)
        have hj := Int.fract_add_floor ((j.1 : ℝ) * Real.pi)
        dsimp [fi, fj] at heq
        push_cast
        linarith
      have hij_ne : ((i.1 : ℤ) - (j.1 : ℤ)) ≠ 0 := by
        intro hz
        apply hij
        apply Fin.ext
        omega
      have hrat : Real.pi =
          (((⌊(i.1 : ℝ) * Real.pi⌋ - ⌊(j.1 : ℝ) * Real.pi⌋ : ℤ) /
            ((i.1 : ℤ) - (j.1 : ℤ)) : ℚ) : ℝ) := by
        push_cast
        have hden : ((i.1 : ℝ) - (j.1 : ℝ)) ≠ 0 := by exact_mod_cast hij_ne
        rw [eq_div_iff hden, mul_comm]
        push_cast at hsub
        exact hsub
      exact irrational_pi ⟨((⌊(i.1 : ℝ) * Real.pi⌋ - ⌊(j.1 : ℝ) * Real.pi⌋ : ℤ) /
        ((i.1 : ℤ) - (j.1 : ℤ)) : ℚ), hrat.symm⟩
    have hdiff_lt : |fi - fj| < 1 / (n.factorial : ℝ) := by
      let m : ℕ := ⌊(N : ℝ) * fi⌋₊
      have hm1 : (m : ℝ) ≤ (N : ℝ) * fi := Nat.floor_le (by positivity)
      have hm2 : (N : ℝ) * fi < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hm3 : (m : ℝ) ≤ (N : ℝ) * fj := by
        have : m = ⌊(N : ℝ) * fj⌋₊ := hval
        rw [this]
        exact Nat.floor_le (by positivity)
      have hm4 : (N : ℝ) * fj < (m : ℝ) + 1 := by
        have : m = ⌊(N : ℝ) * fj⌋₊ := hval
        rw [this]
        exact Nat.lt_floor_add_one _
      have habs : |(N : ℝ) * (fi - fj)| < 1 := by
        rw [abs_lt]
        constructor <;> nlinarith
      have habs2 : |fi - fj| < 1 / (N : ℝ) := by
        rw [abs_mul, abs_of_pos hN_pos] at habs
        rw [lt_div_iff₀ hN_pos]
        linarith
      have hNgt : (n.factorial : ℝ) < (N : ℝ) := by
        dsimp [N]
        push_cast
        linarith
      have hinv : 1 / (N : ℝ) < 1 / (n.factorial : ℝ) :=
        one_div_lt_one_div_of_lt hfac_pos hNgt
      linarith
    rcases lt_or_gt_of_ne hne_f with hlt | hgt
    · refine ⟨(j.1 : ℤ) - (i.1 : ℤ), ⌊(i.1 : ℝ) * Real.pi⌋ - ⌊(j.1 : ℝ) * Real.pi⌋, ?_, ?_⟩
      · have hi := Int.fract_add_floor ((i.1 : ℝ) * Real.pi)
        have hj := Int.fract_add_floor ((j.1 : ℝ) * Real.pi)
        push_cast
        dsimp [fi, fj] at hlt
        linarith
      · have hi := Int.fract_add_floor ((i.1 : ℝ) * Real.pi)
        have hj := Int.fract_add_floor ((j.1 : ℝ) * Real.pi)
        have habs : fj - fi < 1 / (n.factorial : ℝ) := by
          have := (abs_lt.mp hdiff_lt).1
          linarith
        push_cast
        dsimp [fi, fj] at habs
        linarith
    · refine ⟨(i.1 : ℤ) - (j.1 : ℤ), ⌊(j.1 : ℝ) * Real.pi⌋ - ⌊(i.1 : ℝ) * Real.pi⌋, ?_, ?_⟩
      · have hi := Int.fract_add_floor ((i.1 : ℝ) * Real.pi)
        have hj := Int.fract_add_floor ((j.1 : ℝ) * Real.pi)
        push_cast
        dsimp [fi, fj] at hgt
        linarith
      · have hi := Int.fract_add_floor ((i.1 : ℝ) * Real.pi)
        have hj := Int.fract_add_floor ((j.1 : ℝ) * Real.pi)
        have habs : fi - fj < 1 / (n.factorial : ℝ) := (abs_lt.mp hdiff_lt).2
        push_cast
        dsimp [fi, fj] at habs
        linarith
  exact h1 ⟨1, by norm_num⟩
