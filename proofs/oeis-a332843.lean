import OMAStatements.S_oeis_a332843
import Mathlib.Data.Nat.Log

-- Shorter proof by @vpatel233 for Angelini and Duff's A332843.
theorem OMA.solution : type_of% @OMA.S_oeis_a332843.main := fun n a b c ha hb hc sa sb sc hsum => by
  let k := Nat.log 10 n; let p := 10 ^ k; let q := n / 10
  have hp : 0 < p := Nat.pow_pos (by decide)
  have hp_le : p ≤ n := Nat.pow_log_le_self 10 (by omega)
  have plt : q < p := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [Nat.pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 10) n)
  have cl {x : ℕ} (blk : ∃ s w, 0 < w ∧ 10 ^ (w - 1) ≤ n / 10 ^ s ∧ x = n / 10 ^ s % 10 ^ w) (pr : x < n) :
      3 * x < p ∨ x = q ∨ x = n % p := by
    obtain ⟨s, w, _, _, h⟩ := blk
    by_cases hw : w < k
    · have pl : 10 ^ (w + 1) ≤ p := Nat.pow_le_pow_right (by decide) hw
      rw [Nat.pow_succ'] at pl
      have := Nat.mod_lt (n / 10 ^ s) (Nat.pow_pos (by decide : 0 < 10) (n := w)); omega
    have wide : p ≤ 10 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    rcases s with _ | i
    · simp at h
      have := Nat.le_log_of_pow_le (by decide : 1 < 10) (Nat.le_of_not_lt fun t => pr.ne (h.trans (Nat.mod_eq_of_lt t)))
      obtain rfl : w = k := by omega
      exact .inr (.inr h)
    · rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at h
      rw [Nat.mod_eq_of_lt ((Nat.div_le_self q (10 ^ i)).trans_lt (plt.trans_le wide))] at h
      rcases i with _ | j
      · simp at h; exact .inr (.inl h)
      · have : q / 10 ^ (j + 1) ≤ q / 3 := Nat.div_le_div_left ((by decide : 3 ≤ 10).trans (Nat.le_self_pow (Nat.succ_ne_zero j) 10)) (by decide)
        omega
  have : q ≤ n / 3 := Nat.div_le_div_left (by decide) (by decide)
  have := Nat.mod_lt n hp; have := Nat.le_mul_of_pos_right p (Nat.div_pos hp_le hp); have := Nat.mod_add_div n p
  have := cl sa (by omega); have := cl sb (by omega); have := cl sc (by omega); omega
