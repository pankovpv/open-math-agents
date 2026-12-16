import OMAStatements.S_oeis_a078098

open OMA.S_oeis_a078098

private def W (n k : ℕ) : ℕ := let (x, y, z) := window n k; x + 2 * y + z

private lemma stp {n k x y z : ℕ} (h : window n k = (x, y, z)) : window n (k + 1) = (y, z, Nat.dist z (x + y)) := by
  rw [window, h]

private lemma pairs {n k B d q r : ℕ} (hle : q * d + r ≤ B)
    (h : window n k = (B - (q * d + r), q * d + r, B + d - (q * d + r))) :
    window n (k + 2 * q) = (B - r, r, B + d - r) := by
  induction q generalizing k with
  | zero => simpa using h
  | succ q ih =>
    rw [Nat.succ_mul] at hle h
    have h1 := stp h; rw [Nat.dist_eq_sub_of_le (by omega)] at h1
    have h1' : window n (k + 1) = (q * d + d + r, B - (q * d + r), q * d + r) := by rw [h1]; congr 2 <;> omega
    have h2 := stp h1'; rw [Nat.dist_eq_sub_of_le (by omega)] at h2
    have h2' : window n (k + 2) = (B - (q * d + r), q * d + r, B + d - (q * d + r)) := by rw [h2]; congr 2; omega
    rw [show k + 2 * (q + 1) = k + 2 + 2 * q by omega]; exact ih (by omega) h2'

private lemma gains (m q r y : ℕ) :
    ∃ T, ∀ n k x z d L, T + L ≤ d → window n k = (x, y, z) → z = q * d + r → z = x + 2 * y + d →
      ∃ j, k ≤ j ∧ W n k + m * (2 * L) ≤ W n j := by
  induction m generalizing q r y with
  | zero => exact ⟨0, fun _ k _ _ _ _ _ _ _ _ => ⟨k, le_rfl, by simp⟩⟩
  | succ m ih =>
    obtain ⟨T, hT⟩ := ih (q + 1) (2 * (q + 1) * r + y) r
    refine ⟨T + 2 * r, fun n k x z d L hd h hz hx => ?_⟩
    have hs := stp h; rw [Nat.dist_eq_sub_of_le_right (by omega)] at hs
    have hs' : window n (k + 1) = (z + y - (q * d + r), q * d + r, z + y + d - (q * d + r)) := by rw [hs]; congr 2 <;> omega
    have hp := pairs (B := z + y) (d := d) (by omega) hs'
    have hz' : z + y + d - r = (q + 1) * (d - 2 * r) + (2 * (q + 1) * r + y) := by
      calc z + y + d - r = (q + 1) * d + y := by rw [Nat.add_mul, Nat.one_mul]; omega
        _ = (q + 1) * ((d - 2 * r) + 2 * r) + y := by rw [show d - 2 * r + 2 * r = d by omega]
        _ = _ := by rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (q + 1) 2, Nat.add_assoc]
    obtain ⟨i, hi, hg⟩ := hT n (k + 1 + 2 * q) (z + y - r) (z + y + d - r) (d - 2 * r) L (by omega) hp hz' (by omega)
    have he : W n (k + 1 + 2 * q) = W n k + 2 * (d + y) := by simp only [W, hp, h]; omega
    exact ⟨i, by omega, by rw [Nat.succ_mul]; omega⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a078098.main) := by
  rintro ⟨C, hC⟩
  obtain ⟨T, hT⟩ := gains (2 * C + 1) 1 3 1
  let n := T + 2
  obtain ⟨j, _, hj⟩ := hT n 0 1 (2 * n + 1) (2 * n - 2) n (by omega) rfl (by omega) (by omega)
  obtain ⟨t, ht⟩ := hC n (by omega)
  let i := j + t
  have wmono : ∀ a b, a ≤ b → W n a ≤ W n b := fun a b hab => by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact ih.trans <| by cases h : window n b with | mk x p => obtain ⟨y, z⟩ := p; simp only [W, h, stp h]; unfold Nat.dist; omega
  have hji := wmono j i (by omega)
  have hi : W n i ≤ 4 * (C * n) := by
    have wu : W n i = u n i + 2 * u n (i + 1) + u n (i + 2) := by
      cases h : window n i with | mk x p => obtain ⟨y, z⟩ := p; simp only [W, u, h, stp h, stp (stp h)]
    have := (ht i (by omega)).2; have := (ht (i + 1) (by omega)).2; have := (ht (i + 2) (by omega)).2; omega
  have hm : (2 * C + 1) * (2 * n) = 4 * (C * n) + 2 * n := by rw [Nat.add_mul, Nat.one_mul]; congr 1; ac_rfl
  rw [hm] at hj; omega
