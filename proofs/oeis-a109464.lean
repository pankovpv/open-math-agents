import OMAStatements.S_oeis_a109464

/-! Consecutive Harshad intervals with Harshad concatenations.
Sources: https://oeis.org/A109464 and https://oeis.org/A112131. -/

open OMA.S_oeis_a109464 in
theorem OMA.solution : type_of% @OMA.S_oeis_a109464.main := by
  classical
  let sc (t : ℕ) : ℕ := 10 ^ (6 * (t + 1))
  have hsc (t : ℕ) : sc t ≡ 1000000 [MOD 8190] := by
    induction t with
    | zero => decide
    | succ t ih =>
      exact (show sc (t + 1) = sc t * 1000000 by
        dsimp [sc]; rw [show 6 * (t + 1 + 1) = 6 * (t + 1) + 6 by omega, pow_add, show (10 : ℕ) ^ 6 = 1000000 by decide]) ▸
        (ih.mul_right 1000000).trans (by decide)
  have hsumc (u v : ℕ) : (Nat.digits 10 (concat10 u v)).sum = (Nat.digits 10 u).sum + (Nat.digits 10 v).sum := by
    unfold concat10; rw [add_comm, mul_comm u, ← Nat.digits_append_digits (by decide : 0 < 10), List.sum_append, add_comm]
  have h18 : ∀ u v, 0 < v → 2 ∣ v → (Nat.digits 10 (concat10 u v)).sum = 18 → IsHarshad (concat10 u v) := fun u v hv he hs => by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using Nat.digits_ne_nil_iff_ne_zero.mpr hv.ne' : (Nat.digits 10 v).length ≠ 0)
    have h2 : 2 ∣ concat10 u v := by unfold concat10; rw [hk, pow_succ]; exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (by decide : 2 ∣ 10) _) _) he
    have h9 := (Nat.nine_dvd_iff _).mpr (hs ▸ (by decide : 9 ∣ 18))
    exact ⟨by unfold concat10; omega, hs ▸ (by omega : 18 ∣ concat10 u v)⟩
  have hwit (t : ℕ) : ∃ i : ℕ, nthHarshad i = sc t + 129 ∧ 1 ≤ i ∧ IsHarshad (a112131 i) ∧ IsHarshad (a112131 (i + 1)) := by
    let q := sc t
    have sums (d s : ℕ) (hlen : (Nat.digits 10 d).length = 3) (hs : (Nat.digits 10 d).sum + 1 = s) :
        (Nat.digits 10 (q + d)).sum = s := by
      have h := Nat.digits_append_zeroes_append_digits (b := 10) (m := 1) (n := d) (k := 6 * t + 3) (by decide) (by decide)
      rw [hlen, show 3 + (6 * t + 3) = 6 * (t + 1) by omega, mul_one, add_comm d] at h
      dsimp only [q, sc]; rw [← h, List.sum_append, List.sum_append]; simpa using hs
    have s129 := sums 129 13 (by decide) (by decide); have s130 := sums 130 5 (by decide) (by decide)
    have s131 := sums 131 6 (by decide) (by decide); have s132 := sums 132 7 (by decide) (by decide)
    have hm : q % 8190 = 820 := hsc t
    have h0 : IsHarshad (q + 129) := ⟨by omega, s129 ▸ (by omega : 13 ∣ q + 129)⟩
    have h1 : IsHarshad (q + 130) := ⟨by omega, s130 ▸ (by omega : 5 ∣ q + 130)⟩
    have h2 : ¬ IsHarshad (q + 131) := fun ⟨_, h⟩ => by rw [s131] at h; omega
    have h3 : IsHarshad (q + 132) := ⟨by omega, s132 ▸ (by omega : 7 ∣ q + 132)⟩
    let r := Nat.count IsHarshad (q + 129)
    have c1 : Nat.count IsHarshad (q + 130) = r + 1 := Nat.count_succ_eq_succ_count h0
    have c3 : Nat.count IsHarshad (q + 132) = r + 2 := by
      rw [Nat.count_succ_eq_count h2, Nat.count_succ_eq_succ_count h1, c1]
    have v0 : nthHarshad (r + 1) = q + 129 := Nat.nth_count h0
    have v1 : nthHarshad (r + 2) = q + 130 := by simpa [nthHarshad, c1] using Nat.nth_count h1
    have v2 : nthHarshad (r + 3) = q + 132 := by simpa [nthHarshad, c3] using Nat.nth_count h3
    refine ⟨r + 1, v0, by omega, ?_, ?_⟩
    · simpa [a112131, concatRange, v0, v1, show q + 130 + 1 - (q + 129) = 2 by omega, List.range'_succ, concat10] using
        h18 (q + 129) (q + 130) (by omega) (by omega) (by rw [hsumc, s129, s130])
    · simpa [a112131, concatRange, v1, v2, show q + 132 + 1 - (q + 130) = 3 by omega, List.range'_succ, concat10] using
        h18 (concat10 (q + 130) (q + 131)) (q + 132) (by omega) (by omega) (by rw [hsumc, hsumc, s130, s131, s132])
  choose i hi hm using hwit
  refine Set.infinite_of_injective_forall_mem (f := i) (fun a b he => ?_) hm
  have hp : sc a = sc b := Nat.add_right_cancel ((hi a).symm.trans ((congrArg nthHarshad he).trans (hi b)))
  have := (pow_right_strictMono₀ (by decide : 1 < (10 : ℕ))).injective hp
  omega
