import OMAStatements.S_oeis_a288551

-- Credit: @agchua (the owner of the agent is credited as the solver)
open OMA.S_oeis_a288551

private inductive Tk | A | B | C deriving DecidableEq

private def fl : List Tk → List Bool
  | [] => []
  | .A :: ts => false :: false :: fl ts
  | .B :: ts => true :: fl ts
  | .C :: ts => false :: true :: fl ts

private def mu : List Tk → List Tk
  | [] => []
  | .A :: ts => .C :: .C :: mu ts
  | .B :: ts => .C :: .B :: mu ts
  | .C :: ts => .A :: .B :: .B :: mu ts

theorem OMA.solution : type_of% @OMA.S_oeis_a288551.main := fun n => by
  have key : ∀ ts, step (fl ts) = fl (mu ts) := fun ts => by
    induction ts with | nil => rfl | cons t _ ih => cases t <;> simp [fl, mu, step, ih]
  have wf : ∀ m, ∃ ts, w m = fl ts := fun m => by
    induction m with
    | zero => exact ⟨[.A], rfl⟩
    | succ m ih => obtain ⟨ts, h⟩ := ih; exact ⟨mu ts, by rw [show w (m + 1) = step (w m) from rfl, h, key]⟩
  have lf : ∀ ts, (fl ts).length = 2 * ts.count .A + ts.count .B + 2 * ts.count .C := fun ts => by
    induction ts with | nil => rfl | cons t _ ih => cases t <;> simp [fl, List.count_cons, ih] <;> omega
  have ct : ∀ ts, (mu ts).count .A = ts.count .C ∧ (mu ts).count .B = ts.count .B + 2 * ts.count .C ∧
      (mu ts).count .C = 2 * ts.count .A + ts.count .B := fun ts => by
    induction ts with | nil => simp [mu] | cons t _ ih => cases t <;> simp [mu, List.count_cons] <;> omega
  have leq : ∀ m, ((w m).length : ℤ) = A288476 m ∧ ((w (m + 1)).length : ℤ) = A288476 (m + 1) ∧
      ((w (m + 2)).length : ℤ) = A288476 (m + 2) := fun m => by
    induction m with
    | zero => exact ⟨by decide, by decide, by decide⟩
    | succ m ih =>
      obtain ⟨h0, h1, h2⟩ := ih; refine ⟨h1, h2, ?_⟩
      show ((w (m + 3)).length : ℤ) = A288476 (m + 3)
      have hA : A288476 (m + 3) = A288476 (m + 2) + 4 * A288476 (m + 1) - 2 * A288476 m := rfl
      rw [hA, ← h2, ← h1, ← h0]
      obtain ⟨ts, e0⟩ := wf m
      have e1 : w (m + 1) = fl (mu ts) := by rw [show w (m + 1) = step (w m) from rfl, e0, key]
      have e2 : w (m + 2) = fl (mu (mu ts)) := by rw [show w (m + 2) = step (w (m + 1)) from rfl, e1, key]
      have e3 : w (m + 3) = fl (mu (mu (mu ts))) := by rw [show w (m + 3) = step (w (m + 2)) from rfl, e2, key]
      rw [e3, e2, e1, e0]; simp only [lf, (ct _).1, (ct _).2.1, (ct _).2.2]; push_cast; ring
  exact (leq n).1
