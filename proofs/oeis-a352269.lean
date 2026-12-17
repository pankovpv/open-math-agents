import OMAStatements.S_oeis_a352269
import Mathlib

open Finset Nat OMA.S_oeis_a352269

theorem OMA.solution : type_of% @OMA.S_oeis_a352269.main := fun n hn => by
  have sc (a j : ℕ) : ∑ i ∈ range (2 * j + 1), (a + i) = (2 * j + 1) * (a + j) := by
    induction j with
    | zero => simp
    | succ j ih => rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]; ring
  have ei (j : ℕ) : (∃ a ∈ Icc 1 n, ∑ i ∈ range (2 * j + 1), (a + i) = n) ↔ (2 * j + 1) ∣ n ∧ (j + 1) * (2 * j + 1) ≤ n := by
    refine ⟨fun ⟨a, ha, h⟩ => ?_, fun ⟨⟨c, hc⟩, hle⟩ => ?_⟩
    · rw [mem_Icc] at ha; rw [sc] at h
      exact ⟨⟨a + j, h.symm⟩, by rw [← h, mul_comm]; exact mul_le_mul_left _ (by omega)⟩
    · subst hc; have hcj : j + 1 ≤ c := by rw [mul_comm] at hle; exact le_of_mul_le_mul_left hle (by omega)
      refine ⟨c - j, mem_Icc.2 ⟨by omega, by have := Nat.le_mul_of_pos_left c (show 0 < 2 * j + 1 by omega); omega⟩, ?_⟩
      rw [sc, show c - j + j = c by omega]
  have mr (j : ℕ) : j + 1 ≤ A351846 n ↔ (j + 1) * (2 * j + 1) ≤ n := by
    unfold A351846; rw [le_div_iff_mul_le (by norm_num), show (j + 1) * 4 ≤ sqrt (8 * n + 1) + 1 ↔ 4 * j + 3 ≤ sqrt (8 * n + 1) by omega, le_sqrt]
    constructor <;> intro h <;> nlinarith
  have lt_ (j : ℕ) : 2 * j + 1 ≤ A003056 n ↔ (j + 1) * (2 * j + 1) ≤ n := by
    unfold A003056; rw [le_div_iff_mul_le (by norm_num)]
    have : 1 ≤ sqrt (8 * n + 1) := by rw [le_sqrt]; omega
    rw [show (2 * j + 1) * 2 ≤ sqrt (8 * n + 1) - 1 ↔ 4 * j + 3 ≤ sqrt (8 * n + 1) by omega, le_sqrt]
    constructor <;> intro h <;> nlinarith
  rw [show ∑ k ∈ Icc 1 (A351846 n), T n k = ∑ k ∈ (Icc 1 (A351846 n)).filter (fun k => (2 * k - 1) ∣ n), (2 * k - 1) by
    rw [sum_filter]; refine sum_congr rfl fun k hk => ?_
    rw [mem_Icc] at hk; obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    unfold T; rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
    by_cases hd : (2 * j + 1) ∣ n
    · rw [if_pos ((ei j).2 ⟨hd, (mr j).1 hk.2⟩), if_pos hd]
    · rw [if_neg fun h => hd ((ei j).1 h).1, if_neg hd]]
  unfold A341309
  refine sum_nbij' (fun k => 2 * k - 1) (fun d => (d + 1) / 2) (fun k hk => ?_) (fun d hd => ?_) (fun k hk => ?_) (fun d hd => ?_) (fun _ _ => rfl)
  · rw [mem_filter, mem_Icc] at hk; obtain ⟨⟨hk1, hk2⟩, hd⟩ := hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] at hd ⊢
    rw [mem_filter, mem_divisors]; exact ⟨⟨hd, by omega⟩, ⟨j, by ring⟩, (lt_ j).2 ((mr j).1 hk2)⟩
  · rw [mem_filter, mem_divisors] at hd; obtain ⟨⟨hdn, -⟩, ⟨j, rfl⟩, hle⟩ := hd
    rw [mem_filter, mem_Icc, show (2 * j + 1 + 1) / 2 = j + 1 by omega, show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
    exact ⟨⟨by omega, (mr j).2 ((lt_ j).1 hle)⟩, hdn⟩
  · rw [mem_filter, mem_Icc] at hk; show (2 * k - 1 + 1) / 2 = k; omega
  · rw [mem_filter] at hd; obtain ⟨-, ⟨j, rfl⟩, -⟩ := hd; show 2 * ((2 * j + 1 + 1) / 2) - 1 = 2 * j + 1; omega
