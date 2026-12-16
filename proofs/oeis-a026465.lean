import OMAStatements.S_oeis_a026465

namespace OMA.S_oeis_a026465

private def encode (b : Bool) : List ℕ → List Bool
  | [] => []
  | l :: r => List.replicate l b ++ encode (!b) r

private lemma runAux_eq (n m : ℕ) (b : Bool) (t : List Bool) :
    runAux b m (List.replicate n b ++ t) = runAux b (m + n) t := by
  induction n generalizing m with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, runAux, ih, Nat.add_right_comm, Nat.add_assoc]

private lemma runAux_tail (r : List ℕ) (hr : ∀ l ∈ r, 0 < l) (b : Bool) (m : ℕ) :
    runAux b m (encode (!b) r) = m :: r := by
  induction r generalizing b m with
  | nil => simp [encode, runAux]
  | cons l r ih =>
    have hl := hr l (by simp)
    obtain _ | l := l
    · omega
    · have hrec := ih (fun l h => hr l (by simp [h])) (!b) (l + 1)
      cases b <;> simpa [encode, List.replicate_succ, runAux, runAux_eq, Nat.add_comm] using hrec

private lemma lengths_encode (r : List ℕ) (hr : ∀ l ∈ r, 0 < l) (b : Bool) :
    runLengths (encode b r) = r := by
  cases r with
  | nil => rfl
  | cons l r =>
    have hl := hr l (by simp)
    obtain _ | l := l
    · omega
    · simp [encode, List.replicate_succ, runLengths, runAux_eq, runAux_tail r (fun l h => hr l (by simp [h])), Nat.add_comm]

private lemma small_lengths (k : ℕ) : ∀ l ∈ runStage k, l = 1 ∨ l = 2 := by
  induction k with
  | zero => simp [runStage]
  | succ k ih =>
    intro l hl; obtain ⟨a, ha, hl⟩ := List.mem_flatMap.mp hl
    rcases ih a ha with rfl | rfl <;> simp [alpha] at hl <;> tauto

private lemma tau_twice (r : List ℕ) (hr : ∀ l ∈ r, l = 1 ∨ l = 2) (b : Bool) :
    tau (tau (encode b r)) = encode b (r.flatMap alpha) := by
  induction r generalizing b with
  | nil => rfl
  | cons l r ih =>
    have hrec := ih (fun l h => hr l (by simp [h])) (!b)
    rcases hr l (by simp) with rfl | rfl <;> cases b <;> simpa [tau, encode, alpha] using hrec

private lemma stage_encoding (k : ℕ) : thueStage (2 * k) = encode false (runStage k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, show 2 * k + 2 = (2 * k + 1) + 1 by omega, thueStage, thueStage, ih]; exact tau_twice _ (small_lengths k) _

private lemma finite_runs (k : ℕ) : runLengths (thueStage (2 * k)) = runStage k := by
  rw [stage_encoding]; exact lengths_encode _ (fun l h => by rcases small_lengths k l h with rfl | rfl <;> decide) _

private lemma extends_stage (k : ℕ) : ∃ t, runStage (k + 1) = (runStage k ++ t) ++ [1] := by
  induction k with
  | zero => exact ⟨[2], rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t.flatMap alpha ++ [1, 2], ?_⟩
    change (runStage (k + 1)).flatMap alpha = ((runStage k).flatMap alpha ++ _) ++ [1]
    rw [ht]; simp [List.flatMap_append, alpha, List.append_assoc]

private lemma prefix_iff (r : List ℕ) : runPrefix r ↔ ∃ k : ℕ, r <+: runStage k :=
  ⟨fun ⟨k, h⟩ => ⟨k, (finite_runs k ▸ h).trans (List.dropLast_prefix _)⟩,
   fun ⟨k, h⟩ => let ⟨t, ht⟩ := extends_stage k; ⟨k + 1, by rw [finite_runs, ht]; simpa using h.trans (List.prefix_append _ t)⟩⟩

private lemma reverse_flat (r : List ℕ) : (r.flatMap alpha).reverse = r.reverse.flatMap alpha := by
  induction r with
  | nil => rfl
  | cons l r ih =>
    have : (alpha l).reverse = alpha l := by rcases l with _ | _ | _ | l <;> rfl
    simp [List.reverse_append, ih, this, List.flatMap_append]

private lemma pal_stage (k : ℕ) : (runStage k).reverse = runStage k := by
  induction k with | zero => rfl | succ k ih => simp only [runStage, reverse_flat, ih]

private lemma long_stage (k : ℕ) : k ≤ (runStage k).length := by
  induction k with | zero => omega | succ k ih => obtain ⟨t, ht⟩ := extends_stage k; rw [ht]; simp; omega

end OMA.S_oeis_a026465

open OMA.S_oeis_a026465 in
theorem OMA.solution : type_of% @OMA.S_oeis_a026465.main :=
  ⟨prefix_iff, fun m => ⟨runStage m, runStage m, long_stage m, pal_stage m, (prefix_iff _).mpr ⟨m, by simp⟩, .refl _⟩⟩
