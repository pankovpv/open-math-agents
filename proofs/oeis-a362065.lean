import OMAStatements.S_oeis_a362065
import Mathlib

open OMA.S_oeis_a362065

theorem OMA.solution : type_of% @OMA.S_oeis_a362065.main := by
  let ws (l : List (List Char)) : ℕ := (l.flatten.map letterValue).sum
  have hwa (a b : List (List Char)) : ws (a ++ b) = ws a + ws b := by simp [ws, List.flatten_append]
  have t10 : ∀ n < 10, ws (nameBelow1000 n) ≤ 74 := by decide +kernel
  have t100 : ∀ n < 100, ws (nameBelow1000 n) ≤ 364 := by decide +kernel
  have t1000 : ∀ n < 1000, ws (nameBelow1000 n) ≤ 654 := by decide +kernel
  have tfin : ∀ n < 1000, 1 ≤ n → ws (nameBelow1000 n) % n = 0 →
      n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 16 ∨ n = 134 := by decide +kernel
  have tsc : ∀ s < 22, 1 ≤ s → 73 ≤ ws [scaleWord s] ∧ ws [scaleWord s] ≤ 216 := by decide +kernel
  have hns (n : ℕ) (h : n < 1000) (h1 : 1 ≤ n) : name n = nameBelow1000 n := by rw [name, dif_pos h, if_neg (by omega)]
  have hsc (n : ℕ) (h : 1000 ≤ n) : 1 ≤ scaleIndex n ∧ scaleIndex n < 22 ∧ 1000 ^ scaleIndex n ≤ n := by
    have h1 : 1 ≤ Nat.log 1000 n := Nat.le_log_of_pow_le (by norm_num) (by rw [pow_one]; omega)
    exact ⟨by unfold scaleIndex; omega, by unfold scaleIndex; omega,
      le_trans (Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)) (Nat.pow_log_le_self 1000 (by omega))⟩
  have hsp (n : ℕ) (h : 1000 ≤ n) : letterSum n = letterSum (n / 1000 ^ scaleIndex n) + ws [scaleWord (scaleIndex n)] +
      if n % 1000 ^ scaleIndex n = 0 then 0 else letterSum (n % 1000 ^ scaleIndex n) := by
    change ws (name n) = _; rw [name, dif_neg (by omega), hwa, hwa]; split_ifs <;> simp [letterSum, ws]
  have hbd : ∀ n, 1 ≤ n → letterSum n + 216 ≤ 290 * (Nat.log 10 n + 1) := fun n => by
    induction n using Nat.strong_induction_on with | _ n ih =>
    intro hn
    by_cases hs : n < 1000
    · change ws (name n) + _ ≤ _; rw [hns n hs hn]
      by_cases h10 : n < 10
      · have := t10 n h10; omega
      by_cases h100 : n < 100
      · have := t100 n h100; have : 1 ≤ Nat.log 10 n := Nat.le_log_of_pow_le (by norm_num) (by omega); omega
      · have := t1000 n hs; have : 2 ≤ Nat.log 10 n := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega); omega
    · obtain ⟨hs1, hs2, hsp'⟩ := hsc n (by omega)
      rw [hsp n (by omega)]
      set s := scaleIndex n; have hS := (tsc s hs2 hs1).2; have hpos : 0 < 1000 ^ s := by positivity
      set q := n / 1000 ^ s; set r := n % 1000 ^ s
      have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le hpos).2 (by omega)
      have hqlt : q < n := Nat.div_lt_self (by omega) (lt_of_lt_of_le (by norm_num : 1 < 1000) (Nat.le_self_pow (by omega) _))
      have h1000 : (1000 : ℕ) ^ s = 10 ^ (3 * s) := by rw [pow_mul]; norm_num
      have hlq : Nat.log 10 q + 3 * s ≤ Nat.log 10 n := Nat.le_log_of_pow_le (by norm_num) <| by
        rw [pow_add, ← h1000]
        exact (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 10 (by omega))).trans (Nat.div_mul_le_self n _)
      have iq := ih q hqlt hq1
      split_ifs with hr0
      · omega
      · have ir := ih r (lt_of_lt_of_le (Nat.mod_lt _ hpos) hsp') (by omega)
        have hlr : Nat.log 10 r < 3 * s := Nat.log_lt_of_lt_pow (by omega) (h1000 ▸ Nat.mod_lt _ hpos)
        omega
  have hgr : ∀ l, 3 ≤ l → 290 * (l + 1) < 10 ^ l + 216 := fun l hl => by
    induction l, hl using Nat.le_induction with
    | base => norm_num
    | succ l hl ih => rw [pow_succ]; have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 10) hl; omega
  ext n; simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨h1, h⟩ => ?_, fun h => ?_⟩
  · by_cases hs : n < 1000
    · exact tfin n hs h1 (by change ws (name n) % n = 0 at h; rwa [hns n hs h1] at h)
    · have hb := hbd n h1
      have hl : 3 ≤ Nat.log 10 n := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
      have hg := hgr _ hl; have hp := Nat.pow_log_le_self 10 (by omega : n ≠ 0)
      obtain ⟨hs1, hs2, _⟩ := hsc n (by omega)
      have hpos : 0 < letterSum n := by have := (tsc _ hs2 hs1).1; rw [hsp n (by omega)]; omega
      rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · rcases h with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by change ws (name _) % _ = 0; rw [hns _ (by norm_num) (by norm_num)]; decide +kernel⟩
