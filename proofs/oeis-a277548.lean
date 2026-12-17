import OMAStatements.S_oeis_a277548
import Mathlib.Tactic

open OMA.S_oeis_a277548

theorem OMA.solution : type_of% @OMA.S_oeis_a277548.main := fun n hn => by
  have dm (q : ℕ) : lastDigit (5 * q) = lastDigit q := by
    by_cases h : q = 0
    · simp [h]
    · rw [lastDigit]; simp [h]
  have dnz (q r : ℕ) (hr : 0 < r) (hr' : r < 5) : lastDigit (5 * q + r) = r := by rw [lastDigit]; simp [show (5 * q + r) % 5 = r by omega, hr.ne']
  let u (m : ℕ) := Nat.count lastFour (m + 1)
  have u0 : u 0 = 0 := by
    have : ¬ lastFour 0 := by unfold lastFour; rw [lastDigit]; decide
    simp [u, Nat.count_succ, this]
  have st (m : ℕ) : u (m + 1) = u m + if lastDigit (m + 1) = 4 then 1 else 0 := Nat.count_succ _ _
  have pb (q r : ℕ) (hr : r ≤ 4) : u (5 * q + r) = u (5 * q) + if r = 4 then 1 else 0 := by
    induction r with
    | zero => simp
    | succ r ih => rw [show 5 * q + (r + 1) = (5 * q + r) + 1 by omega, st, ih (by omega), if_neg (by omega : r ≠ 4), add_zero, show 5 * q + r + 1 = 5 * q + (r + 1) by omega, dnz q (r + 1) (by omega) (by omega)]
  have fb : ∀ q, u (5 * q) = q + u q := fun q => by
    induction q with
    | zero => simp
    | succ q ih =>
      have h := st (5 * q + 4)
      rw [show 5 * q + 4 + 1 = 5 * (q + 1) by omega, dm, pb q 4 (by decide), if_pos rfl, ih] at h; rw [st q]; omega
  refine ⟨fun he => ?_, fun hs => ?_⟩
  · have ch : ∀ m, 4 * u m ≤ m ∧ (4 * u m = m → Digits01 (u m)) := fun m => by
      induction m using Nat.strong_induction_on with
      | h m ih =>
        by_cases hz : m = 0; · simp [hz, u0, Digits01.zero]
        let q := m / 5; let r := m % 5
        have ⟨bd, dg⟩ := ih q (Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide))
        have rn : u m = q + u q + if r = 4 then 1 else 0 := by rw [show m = 5 * q + r by dsimp [q, r]; omega, pb q r (by dsimp [r]; omega), fb]
        by_cases f4 : r = 4
        · rw [if_pos f4] at rn; refine ⟨by omega, fun _ => by convert Digits01.append1 (dg (by omega)) using 1; omega⟩
        · rw [if_neg f4] at rn; refine ⟨by omega, fun _ => by convert Digits01.append0 (dg (by omega)) using 1; omega⟩
    have many : (Set.ofPred lastFour).Infinite :=
      (Set.infinite_range_of_injective (fun _ _ h => by dsimp at h; omega : Function.Injective (5 * · + 4))).mono (by rintro _ ⟨q, rfl⟩; exact dnz q 4 (by decide) (by decide))
    have rk := Nat.count_nth_succ_of_infinite many (n - 1); rw [he] at rk
    have hc : u (4 * n) = n := by dsimp [u]; omega
    exact hc ▸ (ch (4 * n)).2 (by omega)
  · have dr : ∀ {s}, Digits01 s → u (4 * s) = s ∧ (0 < s → lastDigit (4 * s) = 4) := fun h => by
      induction h with
      | zero => simp [u0]
      | @append0 s _ ih => rw [show 4 * (5 * s) = 5 * (4 * s) by omega, fb, ih.1, dm]; exact ⟨by omega, fun hs => ih.2 (by omega)⟩
      | @append1 s _ ih => rw [show 4 * (5 * s + 1) = 5 * (4 * s) + 4 by omega, pb _ 4 (by decide), if_pos rfl, fb, ih.1, dnz _ 4 (by decide) (by decide)]; exact ⟨by omega, fun _ => rfl⟩
    obtain ⟨rk, mem⟩ := dr hs; have hm : lastFour (4 * n) := mem hn
    dsimp [u] at rk; rw [Nat.count_succ, if_pos hm] at rk
    rw [show n - 1 = Nat.count lastFour (4 * n) by omega]; exact Nat.nth_count hm
