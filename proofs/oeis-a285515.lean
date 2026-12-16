import OMAStatements.S_oeis_a285515
import Mathlib

open OMA.S_oeis_a285515

private def dbl : List ℕ → List ℕ
  | [] => []
  | x :: t => x :: x :: dbl t

theorem OMA.solution : type_of% @OMA.S_oeis_a285515.main := fun i hi => by
  have pd : ∀ u, phi (dbl u) = dbl (psi u) := fun u => by
    induction u with
    | nil => rfl
    | cons x t ih =>
      cases x with
      | zero => show phi (0 :: 0 :: dbl t) = dbl (1 :: 1 :: psi t); rw [show phi (0 :: 0 :: dbl t) = 1 :: 1 :: 1 :: 1 :: phi (dbl t) from rfl, ih]; rfl
      | succ n => show phi ((n + 1) :: (n + 1) :: dbl t) = dbl (0 :: 1 :: 0 :: 1 :: psi t); rw [show phi ((n + 1) :: (n + 1) :: dbl t) = 0 :: 0 :: 1 :: 1 :: 0 :: 0 :: 1 :: 1 :: phi (dbl t) from rfl, ih]; rfl
  have pa : ∀ u v, psi (u ++ v) = psi u ++ psi v := fun u v => by
    induction u with | nil => rfl | cons x t ih => cases x <;> simp [psi, ih]
  have pia : ∀ k u v, psi^[k] (u ++ v) = psi^[k] u ++ psi^[k] v := fun k => by
    induction k with | zero => intros; rfl | succ k ih => intro u v; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, pa, ih]
  have pl : ∀ u, ∀ x ∈ psi u, x = 0 ∨ x = 1 := fun u => by
    induction u with
    | nil => simp [psi]
    | cons y t ih =>
      cases y with
      | zero => intro x hx; simp only [psi, List.mem_cons] at hx; rcases hx with rfl | rfl | hx <;> simp_all
      | succ _ => intro x hx; simp only [psi, List.mem_cons] at hx; rcases hx with rfl | rfl | rfl | rfl | hx <;> simp_all
  have trd : ∀ u, (∀ x ∈ u, x = 0 ∨ x = 1) → tr (dbl u) = u := fun u => by
    induction u with
    | nil => intro _; rfl
    | cons x t ih =>
      intro hu; have ht : ∀ y ∈ t, y = 0 ∨ y = 1 := fun y hy => hu y (by simp [hy])
      rcases hu x (by simp) with rfl | rfl
      · show tr (0 :: 0 :: dbl t) = 0 :: t; rw [show tr (0 :: 0 :: dbl t) = 0 :: tr (dbl t) from rfl, ih ht]
      · show tr (1 :: 1 :: dbl t) = 1 :: t; rw [show tr (1 :: 1 :: dbl t) = 1 :: tr (dbl t) from rfl, ih ht]
  have pis : ∀ k, phiIter (k + 1) = dbl (psi^[k] [1]) := fun k => by
    induction k with | zero => rfl | succ k ih => unfold phiIter at ih ⊢; rw [Function.iterate_succ_apply', ih, pd, ← Function.iterate_succ_apply' psi]
  have lpsi : ∀ u, 2 * u.length ≤ (psi u).length := fun u => by
    induction u with | nil => simp [psi] | cons x t ih => cases x <;> simp [psi] <;> omega
  have lpi : ∀ k, 2 ^ k ≤ (psi^[k] [1]).length := fun k => by
    induction k with | zero => simp | succ k ih => rw [Function.iterate_succ_apply', pow_succ]; have := lpsi (psi^[k] [1]); omega
  unfold A285515 limPsi
  rw [show 2 * i + 2 = (2 * i + 1) + 1 by ring, pis, trd _ (by rw [show 2 * i + 1 = 2 * i + 1 from rfl, Function.iterate_succ_apply']; exact pl _),
    show psiIter (2 * i + 1 + 1) = psi^[2 * i + 1] [1] ++ psi^[2 * i + 1] [1] by unfold psiIter; rw [Function.iterate_succ_apply, show psi [0] = [1] ++ [1] from rfl, pia],
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by have := lpi (2 * i + 1); have : 2 * i + 1 < 2 ^ (2 * i + 1) := Nat.lt_two_pow_self; omega)]
