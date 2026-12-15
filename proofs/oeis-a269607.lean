import OMAStatements.S_oeis_a269607
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_oeis_a269607 PowerSeries
open scoped Classical BigOperators

private def tup {α : Type*} (a b c d : α) (i : Fin 4) : α :=
  match i.val with | 0 => a | 1 => b | 2 => c | _ => d

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a269607.main := by
  let poly (x : ℤ) : ℤ := x ^ 4 + 4 * x ^ 3 + 4 * x ^ 2 - x
  have hap (n : ℕ) (hn : 0 < n) : a n = poly n := by
    let ind (p : Prop) : ℤ := if p then 1 else 0
    let t0 (w : Fin 4 → Fin (n + 1)) := w 0 = w 1 ∧ w 1 = w 2
    let t1 (w : Fin 4 → Fin (n + 1)) := w 1 = w 2 ∧ w 2 = w 3
    let sm (w : Fin 4 → Fin (n + 1)) := w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3
    let u1 (w : Fin 4 → Fin (n + 1)) := w 0 = w 1 ∧ w 2 = w 3 ∧ (w 0).val + 1 = (w 2).val
    let d1 (w : Fin 4 → Fin (n + 1)) := w 0 = w 1 ∧ w 2 = w 3 ∧ (w 2).val + 1 = (w 0).val
    have hind (w : Fin 4 → Fin (n + 1)) :
        ind (valid w) = 1 - ind (t0 w) - ind (t1 w) + ind (sm w) - ind (u1 w) - ind (d1 w) := by
      have hv : valid w ↔ ((pair w 0 → pair w 1 → allowed w 0 1) ∧
          (pair w 0 → pair w 2 → ¬ pair w 1 → allowed w 0 2)) ∧ (pair w 1 → pair w 2 → allowed w 1 2) := by
        simp +decide [valid, Fin.forall_fin_succ]
      simp [ind, hv, pair, allowed, t0, t1, sm, u1, d1, Fin.ext_iff]; split_ifs <;> omega
    have hsi (p : (Fin 4 → Fin (n + 1)) → Prop) : (∑ w, ind (p w)) = (Nat.card {w // p w} : ℤ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact Finset.sum_boole p _
    obtain ⟨ht, hu, hs, hp, hm⟩ :
        Nat.card {w // t0 w} = Nat.card (Fin (n + 1) × Fin (n + 1)) ∧
        Nat.card {w // t1 w} = Nat.card (Fin (n + 1) × Fin (n + 1)) ∧
        Nat.card {w // sm w} = Nat.card (Fin (n + 1)) ∧
        Nat.card {w // u1 w} = Nat.card (Fin n) ∧ Nat.card {w // d1 w} = Nat.card (Fin n) := by
      refine ⟨Nat.card_congr ⟨fun w => (w.1 0, w.1 3), fun x => ⟨tup x.1 x.1 x.1 x.2, rfl, rfl⟩, ?_, fun _ => rfl⟩,
        Nat.card_congr ⟨fun w => (w.1 0, w.1 1), fun x => ⟨tup x.1 x.2 x.2 x.2, rfl, rfl⟩, ?_, fun _ => rfl⟩,
        Nat.card_congr ⟨fun w => w.1 0, fun x => ⟨fun _ => x, rfl, rfl, rfl⟩, ?_, fun _ => rfl⟩,
        Nat.card_congr ⟨fun w => ⟨(w.1 0).val, ?_⟩, fun x => ⟨tup x.castSucc x.castSucc x.succ x.succ, rfl, rfl, rfl⟩, ?_, fun _ => rfl⟩,
        Nat.card_congr ⟨fun w => ⟨(w.1 2).val, ?_⟩, fun x => ⟨tup x.succ x.succ x.castSucc x.castSucc, rfl, rfl, rfl⟩, ?_, fun _ => rfl⟩⟩
      all_goals first
        | have h := w.2.2.2; have h0 := (w.1 0).isLt; have h2 := (w.1 2).isLt; omega
        | intro w; have h := w.2; apply Subtype.ext; funext i
          fin_cases i <;> simp_all [t0, t1, sm, u1, d1, tup, Fin.ext_iff] <;> omega
    have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 4 → Fin (n + 1)))) rfl fun w _ => hind w
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsi, ht, hu, hs, hp, hm,
      Nat.card_prod, Nat.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_fun, Fintype.card_fin] at h
    rw [a, if_neg (by omega : n ≠ 0), h]; push_cast; dsimp only [poly]; ring
  have hrec (n : ℕ) (hn : 5 < n) : a n = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
    simp (disch := omega) [hap, poly]; ring
  refine ⟨?_, hrec⟩
  have ha (n : ℕ) : a n = if n = 0 then 0 else poly n := by
    by_cases hn : n = 0
    · simp [a, hn]
    · simpa [hn] using hap n (by omega)
  rw [show ((1 - X) : PowerSeries ℤ) ^ 5 = 1 - C 5 * X ^ 1 + C 10 * X ^ 2 - C 10 * X ^ 3 + C 5 * X ^ 4 - X ^ 5 by norm_num; ring,
    show (2 * X * (4 + 11 * X - 4 * X ^ 2 + X ^ 3) : PowerSeries ℤ) = C 8 * X ^ 1 + C 22 * X ^ 2 - C 8 * X ^ 3 + C 2 * X ^ 4 by norm_num; ring]
  ext n
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  by_cases hn : n < 6
  · interval_cases n <;> norm_num [ha, poly]
  · simp (disch := omega); have := hrec n (by omega); omega

