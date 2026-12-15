import OMAStatements.S_oeis_a306562
import Mathlib

open OMA.S_oeis_a306562


theorem OMA.solution : type_of% @OMA.S_oeis_a306562.main := by
  let tt (j : ℕ) : ℕ := j * (j + 1) / 2
  have h2t (j : ℕ) : 2 * tt j = j * (j + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd
  have hts (j : ℕ) : tt (j + 1) = tt j + (j + 1) := by have := h2t j; have := h2t (j + 1); nlinarith
  have htm {i j : ℕ} (h : i ≤ j) : tt i ≤ tt j := by
    have := h2t i; have := h2t j; have := Nat.mul_le_mul h (show i + 1 ≤ j + 1 by omega); omega
  have hbe (j k : ℕ) (hj : 1 ≤ j) (h1 : tt (j - 1) < k) (h2 : k ≤ tt j) : blk k = j :=
    le_antisymm (Nat.sInf_le h2) (le_csInf ⟨j, h2⟩ fun i hi => by
      by_contra hlt; have := htm (show i ≤ j - 1 by omega); have hi' : k ≤ tt i := hi; omega)
  let sg (k : ℕ) : ℤ := if blk k % 2 = 1 then 1 else -1
  have has (m : ℕ) : a (m + 1) = a m + sg (m + 1) * ((m + 1 : ℕ) + 1) := by
    unfold a; dsimp only [sg]; rw [Finset.sum_Icc_succ_top (by omega)]; split_ifs <;> ring
  have hsb (n : ℕ) : (if (n + 1) % 2 = 1 then (1 : ℤ) else -1) = (-1) ^ n := by
    rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [if_pos (by omega), show r + r = 2 * r by ring, pow_mul]; norm_num
    · rw [if_neg (by omega), pow_succ, pow_mul]; norm_num
  have hblk (n : ℕ) : ∀ i ≤ n + 1, 2 * a (tt n + i) = 2 * a (tt n) + (-1) ^ n * (2 * i * ((tt n : ℤ) + 1) + i * (i + 1)) := by
    intro i; induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have hb := hbe (n + 1) (tt n + i + 1) (by omega) (by simp only [Nat.add_sub_cancel]; omega) (by rw [hts]; omega)
      rw [← Nat.add_assoc, has]; dsimp only [sg]; rw [hb, hsb, mul_add, ih (by omega)]; push_cast; ring
  have hval (n : ℕ) : 16 * a (tt n) = (-1) ^ (n + 1) * (2 * n + 1) * (2 * n ^ 2 + 2 * n + 5) + 21 := by
    induction n with
    | zero => simp [tt, a]
    | succ n ih =>
      have hb := hblk n (n + 1) le_rfl; rw [← hts] at hb
      have ht : (2 : ℤ) * (tt n : ℤ) = n * (n + 1) := by exact_mod_cast h2t n
      have e : 16 * a (tt (n + 1)) = 8 * (2 * a (tt (n + 1))) := by ring
      rw [e, hb]
      have e2 : 8 * (2 * a (tt n) + (-1) ^ n * (2 * ((n + 1 : ℕ) : ℤ) * ((tt n : ℤ) + 1) +
          ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) + 1))) =
          16 * a (tt n) + 8 * (-1) ^ n * ((n + 1 : ℤ) * (2 * (tt n : ℤ)) + 2 * (n + 1) + (n + 1) * (n + 2)) := by
        push_cast; ring
      rw [e2, ih, ht]; push_cast; ring
  refine ⟨fun n _ => hval n, fun m hm => ?_⟩
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hsp : 1 ≤ blk (m' + 1) ∧ tt (blk (m' + 1) - 1) < m' + 1 ∧ m' + 1 ≤ tt (blk (m' + 1)) := by
      have hmem : m' + 1 ≤ tt (blk (m' + 1)) :=
        Nat.sInf_mem (s := {j | m' + 1 ≤ tt j}) ⟨m' + 1, by change m' + 1 ≤ tt (m' + 1); have := h2t (m' + 1); nlinarith⟩
      have h1 : 1 ≤ blk (m' + 1) := by
        by_contra h0
        have : blk (m' + 1) = 0 := by omega
        rw [this] at hmem; simp [tt] at hmem
      refine ⟨h1, ?_, hmem⟩
      by_contra hc; have : blk (m' + 1) ≤ blk (m' + 1) - 1 := Nat.sInf_le (by show m' + 1 ≤ tt (blk (m' + 1) - 1); omega); omega
    have hkey : sg (m' + 1) ≠ sg (m' + 2) ↔ ∃ n, 1 ≤ n ∧ m' + 1 = tt n := by
      refine ⟨fun hne => ⟨blk (m' + 1), hsp.1, by
        by_contra hc
        have := hbe (blk (m' + 1)) (m' + 2) hsp.1 (by omega) (by omega)
        exact hne (by dsimp only [sg]; rw [this])⟩, fun ⟨n, hn, heq⟩ => ?_⟩
      have e1 := hbe n (tt n) hn (by obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩; rw [hts]; simp) le_rfl
      have e2 := hbe (n + 1) (tt n + 1) (by omega) (by simp) (by rw [hts]; omega)
      rw [show m' + 2 = m' + 1 + 1 by omega, heq]; dsimp only [sg]; rw [e1, e2]
      rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;> [rw [if_neg (by omega), if_pos (by omega)]; rw [if_pos (by omega), if_neg (by omega)]] <;> norm_num
    have e : (a (m' + 1 - 1) - a (m' + 1)) * (a (m' + 1 + 1) - a (m' + 1)) =
        -(sg (m' + 1) * sg (m' + 2)) * (((m' : ℤ) + 2) * ((m' : ℤ) + 3)) := by
      rw [Nat.add_sub_cancel, has (m' + 1), has m']; push_cast; ring
    rw [e]; show _ ↔ ∃ n, 1 ≤ n ∧ m' + 1 = tt n; rw [← hkey]
    have hpos : (0 : ℤ) < ((m' : ℤ) + 2) * ((m' : ℤ) + 3) := by positivity
    have hsc (k : ℕ) : sg k = 1 ∨ sg k = -1 := by dsimp [sg]; split_ifs <;> simp
    rcases hsc (m' + 1) with h1 | h1 <;> rcases hsc (m' + 2) with h2 | h2 <;>
      rw [h1, h2] <;> constructor <;> intro h <;> first | exact absurd rfl h | nlinarith | norm_num
