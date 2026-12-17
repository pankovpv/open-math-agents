import OMAStatements.S_oeis_a000111

open Filter OMA.S_oeis_a000111

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a000111.main) := fun h => by
  let x := Real.pi / 2
  have hx : 1 < x := by dsimp [x]; linarith [Real.pi_gt_three]
  have hx2 : x ≤ 2 := by dsimp [x]; linarith [Real.pi_lt_four]
  have hx0 : 0 ≤ x := by linarith
  let M (u : ℝ) := x / (2 + x / u)
  let D (k : ℕ) (v : ℝ) := 2 - x / (4 * (k : ℝ) + 3 + v)
  let S (k : ℕ) (v : ℝ) := 4 * (k : ℝ) + 1 - x / D k v
  let T (n k : ℕ) := Utrunc (n + 1) k x
  have hM {u : ℝ} (hu : 0 ≤ u) : 0 ≤ M u := by dsimp [M]; positivity
  have hD (k : ℕ) {v : ℝ} (hv : 0 ≤ v) : 1 ≤ D k v := by
    have : x / (4 * (k : ℝ) + 3 + v) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [show 0 ≤ (k : ℝ) by positivity])
    dsimp [D]; linarith
  have lo (k : ℕ) {v : ℝ} (hv : 0 ≤ v) : 4 * (k : ℝ) - 1 ≤ S k v := by
    have hd := hD k hv; have : x / D k v ≤ 2 := (div_le_iff₀ (by linarith)).2 (by linarith); dsimp [S]; linarith
  have bd : ∀ n (k : ℕ), 4 * (k : ℝ) - 1 ≤ T n k := fun n => by
    induction n with
    | zero => intro k; exact lo k (hM le_rfl)
    | succ n ih => intro k; have e := ih (k + 1); push_cast at e; exact lo k (hM (by linarith [show 0 ≤ (k : ℝ) by positivity]))
  have tp (n k : ℕ) : 0 < T n (k + 1) := by have e := bd n (k + 1); push_cast at e; linarith [show 0 ≤ (k : ℝ) by positivity]
  have cmp (k : ℕ) {u v : ℝ} (hu : 0 < u) (hv : v = 0 ∨ u ≤ v) : S k (M u) ≤ S k (M v) := by
    have ord : 0 ≤ x / v ∧ x / v ≤ x / u := hv.elim (fun e => by subst e; simpa using div_nonneg hx0 hu.le)
      fun huv => ⟨div_nonneg hx0 (hu.le.trans huv), div_le_div_of_nonneg_left hx0 hu huv⟩
    have hm : M u ≤ M v := div_le_div_of_nonneg_left hx0 (by linarith [ord.1]) (by linarith [ord.2])
    have hd : D k (M u) ≤ D k (M v) := sub_le_sub_left (div_le_div_of_nonneg_left hx0 (by have := hM hu.le; positivity) (by linarith)) _
    exact sub_le_sub_left (div_le_div_of_nonneg_left hx0 (by linarith [hD k (hM hu.le)]) hd) _
  have dec : ∀ n k, T (n + 1) k ≤ T n k := fun n => by
    induction n with
    | zero => intro k; exact cmp k (tp 0 k) (Or.inl rfl)
    | succ n ih => intro k; exact cmp k (tp (n + 1) k) (Or.inr (ih (k + 1)))
  let f (n : ℕ) := T n 0
  have hb (n : ℕ) : -1 ≤ f n := by simpa [f] using bd n 0
  have lim : Tendsto (fun n => Utrunc n 0 x) atTop (nhds (iInf f)) :=
    (tendsto_add_atTop_iff_nat 1).mp (tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => dec n 0) ⟨-1, by rintro _ ⟨n, rfl⟩; exact hb n⟩)
  have he := h x (iInf f) lim; have hlow : -1 ≤ iInf f := le_ciInf hb
  rw [Real.tan_eq_sin_div_cos, show Real.cos x = 0 from Real.cos_pi_div_two] at he
  simp only [div_zero, add_zero] at he
  by_cases hz : iInf f = 0
  · simp [hz] at he
  · field_simp [hz] at he; linarith
