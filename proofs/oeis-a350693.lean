import OMAStatements.S_oeis_a350693
open OMA.S_oeis_a350693

private lemma sound b f k z (h : search b f k z = true) : represents b k z := by
  induction f generalizing k z with
  | zero => simp [search] at h; exact ⟨[], by simp [h.1], by simp [value, h.2]⟩
  | succ f ih =>
    by_cases hk : k = 0
    · simp [search, hk] at h; exact ⟨[], by simp [hk], by simp [h, value]⟩
    · simp only [search, if_neg hk, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨d, hd, ⟨_, hm⟩, hr⟩ := h
      obtain ⟨ds, hs, hv⟩ := ih _ _ hr
      refine ⟨d :: ds, by simp only [List.sum_cons, hs]; omega, ?_⟩
      simp only [value, hv]
      have := Int.ediv_mul_cancel_of_emod_eq_zero hm
      linarith [mul_comm b ((z - d) / b)]

private lemma complete (b : ℤ) (hb : 2 ≤ b.natAbs) (ds : List ℕ) (f : ℕ)
    (hf : ds.sum + (value b ds).natAbs ≤ f) : search b f ds.sum (value b ds) = true := by
  induction ds generalizing f with
  | nil => cases f <;> simp [search, value]
  | cons d ds ih =>
    let v := value b ds
    let z : ℤ := d + b * v
    change search b f (d + ds.sum) z = true
    change d + ds.sum + z.natAbs ≤ f at hf
    have hb' : b ≠ 0 := fun e => by simp [e] at hb
    by_cases hz : d = 0 ∧ z = 0
    · obtain ⟨hd, hz⟩ := hz
      have hv : value b ds = 0 := by simpa [z, hd, hb'] using hz
      simpa [hd, hz, hv] using ih f (by simpa [hd, hz, hv] using hf)
    by_cases hk : d + ds.sum = 0
    · have hempty (l : List ℕ) (h : l.sum = 0) : value b l = 0 := by
        induction l with | nil => rfl | cons x xs ih => simp only [List.sum_cons, Nat.add_eq_zero_iff] at h; simp [value, h.1, ih h.2]
      have he : z = 0 := hempty (d :: ds) hk
      cases f <;> simp [search, hk, he]
    have diff : z - d = b * v := by dsimp [z]; ring
    have hle := Int.natAbs_sub_le z (d : ℤ)
    rw [diff, Int.natAbs_mul, Int.natAbs_natCast] at hle
    have strict : v.natAbs < z.natAbs + d := by
      by_cases hv : v.natAbs = 0
      · by_contra! e; exact hz ⟨by omega, Int.natAbs_eq_zero.mp (by omega)⟩
      · have := Nat.mul_le_mul_right v.natAbs hb; omega
    cases f with
    | zero => omega
    | succ f =>
      simp only [search, if_neg hk, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨d, by omega, ⟨by tauto, by rw [diff]; simp⟩, ?_⟩
      rw [diff, Int.mul_ediv_cancel_left _ hb', show d + ds.sum - d = ds.sum by omega]
      exact ih _ (by change ds.sum + v.natAbs ≤ f; omega)

private noncomputable def bases :=
  ((Finset.Icc (-1739 : ℤ) 1741).filter fun b => 2 ≤ b.natAbs ∧ (b - 1 ∣ 1716 ∨ b - 1 ∣ -1740)).filter fun b =>
    search b (12 + 1728) 12 1728 || search b (12 + 1728) 12 (-1728)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a350693.main := by
  have alg b k z (hb : 2 ≤ b.natAbs) : represents b k z ↔ search b (k + z.natAbs) k z = true :=
    ⟨fun ⟨ds, h1, h2⟩ => h1 ▸ h2 ▸ complete b hb ds _ le_rfl, sound b _ _ _⟩
  have hbc b : admits b 12 ↔ b ∈ bases := by
    simp only [bases, Finset.mem_filter, Bool.or_eq_true]
    refine ⟨fun ⟨_, ha⟩ => ?_, fun ⟨⟨_, hm, _⟩, hr⟩ => ⟨fun e => by simp [e] at hm,
      hr.imp (alg _ _ _ hm).2 (alg _ _ _ hm).2⟩⟩
    have hobs (ds : List ℕ) : b - 1 ∣ value b ds - ds.sum := by
      induction ds with
      | nil => simp [value]
      | cons d ds ih => obtain ⟨q, hq⟩ := ih; exact ⟨q + value b ds, by simp only [value, List.sum_cons, Nat.cast_add]; linear_combination hq⟩
    have hd : b - 1 ∣ 1716 ∨ b - 1 ∣ -1740 :=
      ha.imp (fun ⟨ds, hs, hv⟩ => by simpa [hs, hv] using hobs ds) (fun ⟨ds, hs, hv⟩ => by simpa [hs, hv] using hobs ds)
    have hm : 2 ≤ b.natAbs := by
      by_contra! hm
      have hsm (ds : List ℕ) : (value b ds).natAbs ≤ ds.sum := by
        induction ds with
        | nil => simp [value]
        | cons d ds ih =>
          have h := Int.natAbs_add_le (d : ℤ) (b * value b ds)
          simp only [Int.natAbs_natCast, Int.natAbs_mul] at h
          have := Nat.mul_le_mul_right (value b ds).natAbs (show b.natAbs ≤ 1 by omega)
          simp only [value, List.sum_cons, one_mul] at *; omega
      rcases ha with ⟨ds, hs, hv⟩ | ⟨ds, hs, hv⟩ <;> have e := hsm ds <;> rw [hv, hs] at e <;> norm_num at e
    have bd : (b - 1).natAbs ≤ 1740 := by
      rcases hd with d | d
      · exact (Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr d)).trans (by decide)
      · exact Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr d)
    exact ⟨⟨Finset.mem_Icc.2 (by omega), hm, hd⟩, ha.imp (alg _ _ _ hm).1 (alg _ _ _ hm).1⟩
  refine ⟨alg, bases, hbc, ?_, ?_, ?_⟩ <;> decide
