import OMAStatements.S_oeis_a248573
open OMA.S_oeis_a248573 Function

private def sc (x : ℕ) := if Even x then x / 2 else (3 * x + 1) / 2
private def L (x : ℕ) := ∃ l, x ∈ row l

private lemma ch {x y : ℕ} : x ∈ children y ↔ sc x = y := by
  by_cases hy : y % 3 = 2 <;> simp [children, hy, sc, Nat.even_iff] <;> split <;> omega

private lemma rn {k x : ℕ} : x ∈ row (k + 3) ↔ sc x ∈ row (k + 2) := by
  simp [row, List.mem_flatMap, ch]

private lemma par {k x : ℕ} (hx : x ∈ row (k + 1)) : sc x ∈ row k := by
  match k with
  | 0 => obtain rfl : x = 2 := by simpa [row] using hx
         decide
  | 1 => obtain rfl : x = 4 := by simpa [row] using hx
         decide
  | k + 2 => exact rn.mp hx

private lemma step (x : ℕ) : L x ↔ L (sc x) := by
  refine ⟨fun ⟨k, h⟩ => ?_, fun ⟨k, h⟩ => ?_⟩
  · cases k with
    | zero => obtain rfl : x = 1 := by simpa [row] using h
              exact ⟨1, by decide⟩
    | succ k => exact ⟨k, par h⟩
  · match k with
    | 0 => obtain rfl : x = 2 := by have : x ∈ children 1 := ch.mpr (by simpa [row] using h); simpa [children] using this
           exact ⟨1, by decide⟩
    | 1 => rcases (by have : x ∈ children 2 := ch.mpr (by simpa [row] using h); simpa [children] using this : x = 1 ∨ x = 4) with rfl | rfl
           · exact ⟨0, by decide⟩
           · exact ⟨2, by decide⟩
    | k + 2 => exact ⟨k + 3, rn.mpr h⟩

private lemma osc {x : ℕ} (hx : ¬ Even x) : collatzStep (collatzStep x) = sc x ∧ sc (collatzStep x) = sc x := by
  have he : Even (3 * x + 1) := by rw [Nat.even_iff] at hx ⊢; omega
  simp [collatzStep, sc, hx, he]

private lemma lh {k x : ℕ} (h : collatzStep^[k] x = 1) : L x := by
  induction k generalizing x with
  | zero => exact ⟨0, by simpa [row] using h⟩
  | succ k ih =>
    have hn := ih (x := collatzStep x) h
    apply (step x).mpr
    by_cases hx : Even x
    · simpa [sc, collatzStep, hx] using hn
    · simpa only [(osc hx).2] using (step _).mp hn

private lemma hr {k x : ℕ} (h : x ∈ row k) : ∃ j, collatzStep^[j] x = 1 := by
  induction k generalizing x with
  | zero => exact ⟨0, by simpa [row] using h⟩
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih (par h)
    by_cases hx : Even x
    · exact ⟨j + 1, by simpa [iterate_succ_apply, sc, collatzStep, hx] using hj⟩
    · exact ⟨j + 2, by simpa only [iterate_succ_apply, (osc hx).1] using hj⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a248573.main :=
  ⟨fun h x hx => let ⟨_, hk⟩ := h x (Nat.pos_of_ne_zero fun e => by simp [e] at hx); lh hk,
   fun h x => Nat.strong_induction_on x fun x ih hx => by
     rcases Nat.even_or_odd x with he | ho
     · obtain ⟨j, hj⟩ := ih (x / 2) (by omega) (by rw [Nat.even_iff] at he; omega)
       exact ⟨j + 1, by simpa [iterate_succ_apply, collatzStep, he] using hj⟩
     · obtain ⟨_, hk⟩ := h x ho; exact hr hk⟩
