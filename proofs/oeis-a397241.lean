import OMAStatements.S_oeis_a397241
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open PowerSeries OMA.S_oeis_a397241 in
theorem OMA.solution : type_of% @OMA.S_oeis_a397241.main := by
  intro A hA0 hA1 hEq n
  rw [← ZMod.intCast_eq_one_iff_odd]
  let a : PowerSeries (ZMod 2) := map (Int.castRingHom (ZMod 2)) A
  let U : PowerSeries (ZMod 2) := mk fun _ => 1
  have hUp : ∀ m, 1 ≤ m → ∀ k, coeff k (U ^ m) = (Nat.choose (k + m - 1) k : ZMod 2) := by
    intro m; induction m with
    | zero => omega
    | succ j ih =>
      rcases j with _ | i
      · intro _ k; simp [U]
      · intro _ k
        rw [pow_succ, coeff_mul, Finset.sum_congr rfl fun p _ => by
            rw [ih (by omega) p.1, coeff_mk, mul_one, show p.1 + (i + 1) - 1 = p.1 + i by omega],
          ← Nat.cast_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x _ => Nat.choose (x + i) x),
          show k + (i + 1 + 1) - 1 = k + i + 1 by omega]
        congr 1; clear ih
        induction k with
        | zero => simp
        | succ t iht =>
          rw [Finset.sum_range_succ, iht, show t + 1 + i = t + i + 1 by omega]
          exact (Nat.choose_succ_succ (t + i + 1) t).symm
  have hev : ∀ m, 1 ≤ m → 2 ∣ Nat.choose (2 * m) m := fun m hm => by
    have h := Nat.add_one_mul_choose_eq (2 * m - 1) (m - 1)
    rw [show 2 * m - 1 + 1 = 2 * m by omega, show m - 1 + 1 = m by omega] at h
    exact ⟨Nat.choose (2 * m - 1) (m - 1), Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (by linarith)⟩
  suffices h : ∀ k, coeff k a = 1 by simpa [a, coeff_map] using h n
  intro k; induction k using Nat.strong_induction_on with | h k ih =>
  rcases k with _ | _ | j
  · simp [a, coeff_map, coeff_zero_eq_constantCoeff, hA0]
  · simp [a, coeff_map, hA1]
  · set r := j + 2
    have hdiff (m : ℕ) : coeff r (a ^ m) - coeff r (U ^ m) = (m : ZMod 2) * (coeff r a - 1) := by
      have ha0 : constantCoeff a = 1 := by rw [← coeff_zero_eq_constantCoeff]; exact ih 0 (by omega)
      obtain ⟨T, hT⟩ : (X : PowerSeries (ZMod 2)) ^ r ∣ a - U :=
        X_pow_dvd_iff.mpr fun t ht => by simp [ih t ht, U]
      have sh (W : PowerSeries (ZMod 2)) : coeff r (X ^ r * W) = constantCoeff W := by
        simpa [coeff_zero_eq_constantCoeff] using coeff_X_pow_mul W r 0
      rw [← map_sub, show a ^ m - U ^ m = X ^ r * (T * ∑ i ∈ Finset.range m, a ^ i * U ^ (m - 1 - i)) by
          rw [← (Commute.all a U).mul_geom_sum₂ m, hT, mul_assoc],
        sh, map_mul, show constantCoeff T = coeff r a - 1 by rw [← sh, ← hT, map_sub]; simp [U], mul_comm]
      simp [ha0, U]
    have hrel := congrArg (Int.castRingHom (ZMod 2)) (hEq r (by omega))
    simp only [map_mul, map_sub, map_one, map_natCast, ← coeff_map, map_pow] at hrel
    have hU1 : (r : ZMod 2) * coeff r (U ^ r) = 0 := by
      rw [hUp r (by omega) r, show r + r - 1 = 2 * r - 1 by omega, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      rcases Nat.even_or_odd' r with ⟨m, hm | hm⟩
      · exact dvd_mul_of_dvd_left ⟨m, hm⟩ _
      · have h := Nat.add_one_mul_choose_eq (4 * m) (2 * m)
        rw [hm, show 2 * (2 * m + 1) - 1 = 4 * m + 1 by omega,
          show (2 * m + 1) * Nat.choose (4 * m + 1) (2 * m + 1) = (4 * m + 1) * Nat.choose (4 * m) (2 * m) by linarith]
        exact dvd_mul_of_dvd_right (by simpa [show 2 * (2 * m) = 4 * m by ring] using hev (2 * m) (by omega)) _
    have hU2 : coeff r (U ^ (r + 1)) = 0 := by
      rw [hUp (r + 1) (by omega) r, show r + (r + 1) - 1 = 2 * r by omega, ZMod.natCast_eq_zero_iff]
      exact hev r (by omega)
    have hd1 := hdiff r
    have hd2 := hdiff (r + 1)
    change (r : ZMod 2) * coeff r (a ^ r) = ((r : ZMod 2) - 1) * coeff r (a ^ (r + 1)) at hrel
    have hcoef : (r : ZMod 2) * r - ((r : ZMod 2) - 1) * ((r + 1 : ℕ) : ZMod 2) = 1 := by push_cast; ring
    exact sub_eq_zero.mp (by linear_combination (coeff r a - 1) * (-hcoef) - (r : ZMod 2) * hd1 +
      ((r : ZMod 2) - 1) * hd2 - hU1 + ((r : ZMod 2) - 1) * hU2 + hrel)
