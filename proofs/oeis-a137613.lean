import OMAStatements.S_oeis_a137613

open OMA.S_oeis_a137613

private abbrev hits (b : ℕ) := Nat.count (fun k => D k ≠ 1) b
private structure Blk (i b : ℕ) : Prop where
  large : 2 ≤ b
  val : f (b + 1) = 3 * (b + 1)
  cnt : hits b = i
  jmp : jump (2 * i + 6) = 2 * b + 1

private lemma dlin (b j : ℕ) (hv : f (b + j + 1) = 3 * (b + 1) + j) : D (b + j) = Nat.gcd (b + j + 2) (2 * b + 1) := by
  simp only [D, f]; rw [hv, show 3 * (b + 1) + j = 2 * b + 1 + (b + j + 2) by omega]; simp

private lemma g_off (b j : ℕ) : Nat.gcd (b + j + 2) (2 * b + 1) ∣ 2 * j + 3 := by
  have h := Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_left (b + j + 2) (2 * b + 1)) 2) (Nat.gcd_dvd_right _ _)
  rwa [show 2 * (b + j + 2) - (2 * b + 1) = 2 * j + 3 by omega] at h

private lemma adv {i b : ℕ} (h : Blk i b) : (∃ b', Blk (i + 1) b') ∧ (a (i + 1) : ℤ) = A168008 (2 * i + 6) := by
  have hb := h.large; let p := (2 * b + 1).minFac
  have hpr : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ 2 * b + 1 := Nat.minFac_dvd _
  have hodd := hpr.eq_two_or_odd.resolve_left fun he => by rw [he] at hdvd; omega
  have hp2 := hpr.two_le; let r := (p - 3) / 2
  have hr : p = 2 * r + 3 := by dsimp [r]; omega
  have gap (j : ℕ) (hj : j ≤ r) : f (b + j + 1) = 3 * (b + 1) + j ∧ hits (b + j) = i := by
    induction j with
    | zero => simpa using And.intro h.val h.cnt
    | succ j ih =>
      obtain ⟨hv, hc⟩ := ih (by omega)
      have h1 : Nat.gcd (b + j + 2) (2 * b + 1) = 1 := by
        have := Nat.gcd_pos_of_pos_left (2 * b + 1) (show 0 < b + j + 2 by omega)
        by_contra hc1
        have := Nat.minFac_le_of_dvd (show 2 ≤ Nat.gcd (b + j + 2) (2 * b + 1) by omega) (Nat.gcd_dvd_right _ _)
        have := Nat.le_of_dvd (by omega) (g_off b j); omega
      have hd : D (b + j) = 1 := (dlin b j hv).trans h1
      refine ⟨by change f ((b + j) + 2) = _; rw [f, show Nat.gcd _ _ = D (b + j) by simp [D, f], hv, hd]; omega,
        by change Nat.count _ ((b + j) + 1) = i; rw [Nat.count_succ, if_neg (not_not_intro hd)]; simpa using hc⟩
  obtain ⟨hv, hc⟩ := gap r le_rfl
  have hat : Nat.gcd (b + r + 2) (2 * b + 1) = 2 * r + 3 := by
    rw [hr] at hpr hdvd
    have hdb : 2 * r + 3 ∣ 2 * (b + r + 2) := by rw [show 2 * (b + r + 2) = (2 * b + 1) + (2 * r + 3) by omega]; exact dvd_add hdvd dvd_rfl
    have hl : 2 * r + 3 ∣ b + r + 2 := (hpr.dvd_mul.mp hdb).resolve_left fun h2 => by have := Nat.le_of_dvd (by decide : 0 < 2) h2; omega
    exact Nat.dvd_antisymm (g_off b r) (Nat.dvd_gcd hl hdvd)
  have hd := (dlin b r hv).trans hat
  have hne : D (b + r) ≠ 1 := by omega
  have jn (k : ℕ) (hk : 3 ≤ k) : jump (k + 1) = if jump k % 2 = 1 then jump k + (jump k).minFac else jump k - 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩; rfl
  have hfirst : jump (2 * i + 6 + 1) = 2 * b + 1 + p := by rw [jn _ (by omega), h.jmp, if_pos (by omega)]
  refine ⟨⟨b + r + 1, ⟨by omega, ?_, ?_, ?_⟩⟩, ?_⟩
  · change f ((b + r) + 2) = _; rw [f, show Nat.gcd _ _ = D (b + r) by simp [D, f], hv, hd]; omega
  · change Nat.count _ ((b + r) + 1) = i + 1; rw [Nat.count_succ, if_pos hne, ← hc]
  · rw [show 2 * (i + 1) + 6 = (2 * i + 6 + 1) + 1 by omega, jn _ (by omega), hfirst, if_neg (by omega)]; omega
  · have hn := Nat.nth_count (p := fun k => D k ≠ 1) hne
    change Nat.nth _ (hits (b + r)) = b + r at hn; rw [hc] at hn
    simp only [a, Nat.add_sub_cancel, hn, hd, A168008, hfirst, h.jmp]; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a137613.main := by
  have blks (i : ℕ) : ∃ b, Blk i b := by
    induction i with
    | zero => exact ⟨2, ⟨by decide, by decide, by decide, by norm_num [jump]⟩⟩
    | succ i ih => obtain ⟨b, h⟩ := ih; exact (adv h).1
  intro n hn; obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  obtain ⟨b, h⟩ := blks i
  rw [show 2 * (i + 1) + 4 = 2 * i + 6 by omega]; exact (adv h).2
