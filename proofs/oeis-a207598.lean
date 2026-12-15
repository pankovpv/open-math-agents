import OMAStatements.S_oeis_a207598
import Mathlib

open OMA.S_oeis_a207598 PowerSeries

private def RS : List ℕ := [25, 27, 28, 29, 30, 31, 51, 54, 55, 57, 59, 60, 61, 62, 63, 76, 77, 78, 79, 89, 91, 92, 93, 94, 95, 102, 103, 108, 109, 110, 111, 115, 118, 119, 121, 123, 124, 125, 126, 127]

private def cnt (rs : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | h + 1, r => ((below rs r).map (cnt rs h)).sum

theorem OMA.solution : type_of% @OMA.S_oeis_a207598.main := by
  have hrows : rows 7 0 2 = RS := by decide +kernel
  have hbase : ∀ s ∈ RS, cnt RS 5 s + 10 * cnt RS 3 s + 5 * cnt RS 1 s =
      5 * cnt RS 4 s + 10 * cnt RS 2 s + cnt RS 0 s := by decide +kernel
  have hmem : 2 ^ 7 - 1 ∈ RS := by decide +kernel
  have hlen rs h : ∀ r, (tails rs h r).length = cnt rs h r := by
    induction h with
    | zero => intro r; simp [tails, cnt]
    | succ h ih => intro r; rw [cnt, tails, List.length_flatMap]; congr 1; exact List.map_congr_left fun s _ => by simp [ih]
  have hflat (rs : List ℕ) (T : List (List ℕ)) : (rs.flatMap fun r => T.map (r :: ·)).length = rs.length * T.length := by
    induction rs with
    | nil => simp
    | cons r rs ih => rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]; ring
  have ha n : a (n + 1) = ((RS.length * cnt RS n (2 ^ 7 - 1) : ℕ) : ℤ) := by
    change (((rows 7 0 2).flatMap fun r => (tails (rows 7 0 2) n (2 ^ 7 - 1)).map (r :: ·)).length : ℤ) = _
    rw [hflat, hlen, hrows]
  have hall h : ∀ s ∈ RS, cnt RS (h + 5) s + 10 * cnt RS (h + 3) s + 5 * cnt RS (h + 1) s =
      5 * cnt RS (h + 4) s + 10 * cnt RS (h + 2) s + cnt RS h s := by
    induction h with
    | zero => exact hbase
    | succ h ih =>
      intro r _
      have hlin : ∀ l : List ℕ, (∀ s ∈ l, s ∈ RS) →
          (l.map (cnt RS (h + 5))).sum + 10 * (l.map (cnt RS (h + 3))).sum + 5 * (l.map (cnt RS (h + 1))).sum =
          5 * (l.map (cnt RS (h + 4))).sum + 10 * (l.map (cnt RS (h + 2))).sum + (l.map (cnt RS h)).sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons s l ihl =>
          intro hl
          have h1 := ih s (hl s List.mem_cons_self)
          have h2 := ihl fun t ht => hl t (List.mem_cons_of_mem _ ht)
          simp only [List.map_cons, List.sum_cons]; omega
      exact hlin (below RS r) fun s hs => (List.mem_filter.mp hs).1
  have hrec n : a (n + 6) = 5 * a (n + 5) - 10 * a (n + 4) + 10 * a (n + 3) - 5 * a (n + 2) + a (n + 1) := by
    have hZ : (cnt RS (n + 5) (2 ^ 7 - 1) : ℤ) + 10 * cnt RS (n + 3) (2 ^ 7 - 1) + 5 * cnt RS (n + 1) (2 ^ 7 - 1) =
        5 * cnt RS (n + 4) (2 ^ 7 - 1) + 10 * cnt RS (n + 2) (2 ^ 7 - 1) + cnt RS n (2 ^ 7 - 1) := by
      exact_mod_cast hall n (2 ^ 7 - 1) hmem
    rw [ha (n + 5), ha (n + 4), ha (n + 3), ha (n + 2), ha (n + 1), ha n]; push_cast
    linear_combination (RS.length : ℤ) * hZ
  refine ⟨?_, hrec⟩
  have hv : a 0 = 0 ∧ a 1 = 40 ∧ a 2 = 1600 ∧ a 3 = 9240 ∧ a 4 = 30400 ∧ a 5 = 75400 :=
    ⟨rfl, (ha 0).trans (by decide +kernel), (ha 1).trans (by decide +kernel),
      (ha 2).trans (by decide +kernel), (ha 3).trans (by decide +kernel), (ha 4).trans (by decide +kernel)⟩
  rw [show ((1 : PowerSeries ℤ) - X) ^ 5 =
        C 1 * X ^ 0 + C (-5) * X ^ 1 + C 10 * X ^ 2 + C (-10) * X ^ 3 + C 5 * X ^ 4 + C (-1) * X ^ 5 by
      simp only [map_neg, map_ofNat, map_one]; ring,
    show (40 * X * (1 + 35 * X + 41 * X ^ 2 - 5 * X ^ 3) : PowerSeries ℤ) =
        C 40 * X ^ 1 + C 1400 * X ^ 2 + C 1640 * X ^ 3 + C (-200) * X ^ 4 by
      simp only [map_neg, map_ofNat, map_one]; ring]
  ext n
  simp only [mul_add, map_add, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C, coeff_mk, coeff_C]
  by_cases hn : n < 6
  · interval_cases n <;> simp [hv]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have h := hrec m; simp; linarith
