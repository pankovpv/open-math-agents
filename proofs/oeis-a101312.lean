import OMAStatements.S_oeis_a101312
open OMA.S_oeis_a101312

-- Adam M. Kalman's Gregorian calendar conjecture, statement #88252, first disproof #88263.
private lemma wadd (y m d : ℕ) (hy : 1 ≤ y) : weekday (y + 400) m d = weekday y m d := by
  have hl : isLeap (y + 400) = isLeap y := by
    simp only [isLeap, show (y + 400) % 4 = y % 4 by omega, show (y + 400) % 100 = y % 100 by omega,
      show (y + 400) % 400 = y % 400 by omega]
  have hd : daysBeforeMonth (y + 400) m = daysBeforeMonth y m := by simp only [daysBeforeMonth, monthLength, hl]
  unfold weekday; rw [hd]; unfold daysBeforeYear
  obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
  rw [show z + 1 + 400 - 1 = z + 400 by omega, show z + 1 - 1 = z by omega]
  have h1 : (z + 400) / 4 = z / 4 + 100 := by omega
  have h2 : (z + 400) / 100 = z / 100 + 4 := by omega
  have h3 : (z + 400) / 400 = z / 400 + 1 := by omega
  have h4 : z / 100 ≤ z / 4 := Nat.div_le_div_left (by decide) (by decide)
  rw [h1, h2, h3]
  generalize daysBeforeMonth (z + 1) m = c; generalize d - 1 = e
  generalize z / 4 = u at h4 ⊢; generalize z / 100 = v at h4 ⊢; generalize z / 400 = t
  omega

private def ser (d w i : ℕ) := count (1901 + i) d w

private def tot (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => tot f n + f n

private lemma sld (f : ℕ → ℕ) (n : ℕ) : tot (fun i => f (i + 1)) n + f 0 = tot f n + f n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tot]; omega

private lemma cyc (d w k : ℕ) : tot (fun i => ser d w (i + k)) 400 = tot (ser d w) 400 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := sld (fun i => ser d w (i + k)) 400
    have hp : ser d w (400 + k) = ser d w k := by
      unfold ser count
      rw [show 1901 + (400 + k) = (1901 + k) + 400 by omega]
      exact congrArg List.length (List.filter_congr fun i _ => by rw [wadd _ _ _ (by omega)])
    change tot (fun i => ser d w (i + 1 + k)) 400 + ser d w (0 + k) =
      tot (fun i => ser d w (i + k)) 400 + ser d w (400 + k) at h
    rw [Nat.zero_add, hp] at h
    simpa only [show ∀ i, i + (k + 1) = i + 1 + k from fun _ => by omega] using (Nat.add_right_cancel h).trans ih

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a101312.main) := fun h => by
  have ne : tot (ser 13 4) 400 ≠ tot (ser 8 2) 400 := by decide +kernel
  obtain ⟨k, hk | hk⟩ := h 8 2 (by decide) (by decide) (by decide)
  · apply ne; rw [← cyc 8 2 k]; congr 1; funext i
    simpa [a, ser, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using (hk (i + 1) (by omega)).symm
  · apply ne; rw [← cyc 13 4 k]; congr 1; funext i
    simpa [a, ser, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hk (i + 1) (by omega)
