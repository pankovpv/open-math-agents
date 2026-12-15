import OMAStatements.S_oeis_a302393
import Mathlib

open Finset

/-!
# A302393: Barker's recurrence

Write a partition of m into 3 parts as (k, k + j, m - (k + j) - k). Adding 1 to every part maps the
partitions of m bijectively onto the partitions of m + 3 with smallest part at least 2, and it swaps
odd and even parts. Hence, with O(m) and E(m) the total numbers of odd and even parts and
GO(m), GE(m) the corresponding counts over the partitions with smallest part 1,
O(m + 3) = GO(m + 3) + E(m) and E(m + 3) = GE(m + 3) + O(m), so
a(n + 2) = a(n) + u(n) with a(n) = E(3n) and u(n) = GE(3n + 6) + GO(3n + 3). The partitions (1, 1 + j, m - 2 - j)
contribute periodically, giving GO(m + 12) = GO(m) + 12 and GE(m + 12) = GE(m) + 6, so
u(n + 4) = u(n) + 18. Barker's operator is (E^5 - E^4 - E + 1)(E^2 - 1), and these two relations
annihilate it.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a302393.main := by
  let G (p m k : ℕ) := ∑ j ∈ range ((m - k) / 2 + 1 - k),
    ((k + p) % 2 + (k + j + p) % 2 + (m - (k + j) - k + p) % 2)
  let F (p m : ℕ) := ∑ t ∈ range (m / 3), G p m (t + 1)
  have hF2 (p m : ℕ) : F (p + 2) m = F p m :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by omega
  have hG2 (p m k : ℕ) : G (p + 2) m k = G p m k :=
    sum_congr rfl fun _ _ => by omega
  have hF (p m : ℕ) : F p (m + 3) = G p (m + 3) 1 + F (p + 1) m := by
    dsimp only [F]
    rw [show (m + 3) / 3 = m / 3 + 1 by omega, sum_range_succ', add_comm]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    simp only [G, show (m + 3 - (t + 2)) / 2 + 1 - (t + 2) = (m - (t + 1)) / 2 + 1 - (t + 1) by omega]
    exact sum_congr rfl fun j hj => by rw [mem_range] at hj; omega
  have hG12 (p m : ℕ) (hm : 1 ≤ m) : G p (m + 12) 1 = G p m 1 + (12 - 6 * (p % 2)) := by
    simp only [G, show (m + 12 - 1) / 2 + 1 - 1 = (m - 1) / 2 + 1 - 1 + 6 by omega]
    iterate 6 rw [sum_range_succ]
    rw [show ∑ x ∈ range ((m - 1) / 2 + 1 - 1), ((1 + p) % 2 + (1 + x + p) % 2 + (m + 12 - (1 + x) - 1 + p) % 2) =
      ∑ x ∈ range ((m - 1) / 2 + 1 - 1), ((1 + p) % 2 + (1 + x + p) % 2 + (m - (1 + x) - 1 + p) % 2) from
      sum_congr rfl fun x hx => by rw [mem_range] at hx; omega]
    omega
  have ha (n : ℕ) : OMA.S_oeis_a302393.a n = F 1 (3 * n) := by
    simp only [OMA.S_oeis_a302393.a, F, G, show 3 * n / 3 = n by omega, ← Ico_add_one_right_eq_Icc,
      sum_Ico_eq_sum_range]
    exact sum_congr rfl fun t _ => by rw [show 1 + t = t + 1 by omega]
  have hstep (n : ℕ) : (F 1 (3 * n + 6) : ℤ) = F 1 (3 * n) + (G 1 (3 * n + 6) 1 + G 0 (3 * n + 3) 1 : ℕ) := by
    have : F 1 (3 * n + 6) = F 1 (3 * n) + (G 1 (3 * n + 6) 1 + G 0 (3 * n + 3) 1) := by
      rw [show 3 * n + 6 = 3 * n + 3 + 3 by omega, hF, hF, hG2, hF2]; ring
    exact_mod_cast this
  have hu4 (n : ℕ) : ((G 1 (3 * (n + 4) + 6) 1 + G 0 (3 * (n + 4) + 3) 1 : ℕ) : ℤ) =
      (G 1 (3 * n + 6) 1 + G 0 (3 * n + 3) 1 : ℕ) + 18 := by
    have : G 1 (3 * (n + 4) + 6) 1 + G 0 (3 * (n + 4) + 3) 1 =
        G 1 (3 * n + 6) 1 + G 0 (3 * n + 3) 1 + 18 := by
      rw [show 3 * (n + 4) + 6 = 3 * n + 6 + 12 by ring, show 3 * (n + 4) + 3 = 3 * n + 3 + 12 by ring,
        hG12 1 _ (by omega), hG12 0 _ (by omega)]; omega
    exact_mod_cast this
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [ha]
  simp
  have r0 := hstep (m + 1)
  have r1 := hstep (m + 2)
  have r4 := hstep (m + 5)
  have r5 := hstep (m + 6)
  have q0 := hu4 (m + 1)
  have q1 := hu4 (m + 2)
  ring_nf at *
  linear_combination r0 - r1 - r4 + r5 + q1 - q0
