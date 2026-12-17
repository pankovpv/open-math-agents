import OMAStatements.S_oeis_a288524
import Mathlib

open OMA.S_oeis_a288524

private def F : List (Fin 3) → List Bool
  | [] => [true, false, true]
  | k :: r => true :: (List.replicate (k.val + 1) false ++ F r)

private def μ : Fin 3 → List (Fin 3)
  | 0 => [1]
  | 1 => [2]
  | 2 => [1, 0, 0]

private lemma sf (ts : List (Fin 3)) :
    step (F ts) = false :: F (ts.flatMap μ) ∧ step (false :: F ts) = false :: false :: F (ts.flatMap μ) := by
  induction ts with
  | nil => simp [F, step]
  | cons k r ih => fin_cases k <;> simp [F, μ, step, ih, List.replicate]

private lemma lr (ts : List (Fin 3)) :
    (F (((ts.flatMap μ).flatMap μ).flatMap μ)).length + 6 = (F (ts.flatMap μ)).length + 2 * (F ts).length := by
  induction ts with
  | nil => simp [F]
  | cons k r ih => fin_cases k <;> simp [F, μ] <;> omega

private def C : ℕ → List (Fin 3)
  | 0 => []
  | m + 1 => 0 :: 0 :: ((C m).flatMap μ).flatMap μ

private lemma we (m : ℕ) :
    w (2 * m + 1) = false :: F (C m) ∧ w (2 * m + 2) = false :: false :: F ((C m).flatMap μ) := by
  induction m with
  | zero => simp [w, step, F, C]
  | succ m ih =>
    have h : w (2 * m + 3) = false :: F (C (m + 1)) := by rw [w, ih.2]; simp [step, (sf _).1, C, F]
    exact ⟨h, by rw [show 2 * (m + 1) + 2 = 2 * m + 3 + 1 from rfl, w, h, (sf _).2]⟩

private lemma ae (m : ℕ) :
    A288523 (2 * m + 1) = 1 + (F (C m)).length ∧ A288523 (2 * m + 2) = 2 + (F ((C m).flatMap μ)).length ∧
    A288523 (2 * m + 3) = 1 + (F (C (m + 1))).length ∧ A288523 (2 * m + 4) = 2 + (F ((C (m + 1)).flatMap μ)).length := by
  induction m with
  | zero => simp [A288523, C, F, μ]
  | succ m ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have x := lr (C m); have y := lr ((C m).flatMap μ); have z := lr (C (m + 1))
    refine ⟨h3, h4, ?_, ?_⟩
    · show A288523 (2 * m + 5) = 1 + ((F (C (m + 2))).length : ℤ)
      rw [A288523, h4, h3, h2, h1]; simp [C, F, μ] at x y z h3 h4 ⊢; omega
    · show A288523 (2 * m + 1 + 5) = 2 + ((F ((C (m + 2)).flatMap μ)).length : ℤ)
      rw [A288523, show 2 * m + 1 + 4 = 2 * m + 5 from rfl, A288523, h4, h3, h2, h1]; simp [C, F, μ] at x y z h3 h4 ⊢; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a288524.main := fun n => by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m + 1 ∨ n = 2 * m := ⟨n / 2, by omega⟩
  · rw [(we m).1, (ae m).1]; simp [add_comm]
  · rcases m with _ | m
    · simp [w, A288523]
    · rw [show 2 * (m + 1) = 2 * m + 2 from rfl, (we m).2, (ae m).2.1]; simp; ring
