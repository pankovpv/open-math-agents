import OMAStatements.S_oeis_a233637
import Mathlib

open Finset OMA.S_oeis_a233637

private abbrev Row := Fin 2 → Fin 3
private abbrev GPath (n : ℕ) (r : Row) := {A : Fin (n + 1) → Row // A 0 = r ∧ ∀ i : Fin n, BlockOK (A i.castSucc) (A i.succ)}
private def step (f : Row → ℕ) (r : Row) : ℕ := ∑ s : {s : Row // BlockOK r s}, f s.1
private def deg : Row → ℕ := step fun _ => 1
private def act (r : Row) : ℕ := if deg r = 0 then 0 else 1

theorem OMA.solution : type_of% @OMA.S_oeis_a233637.main := by
  let cnt (n : ℕ) (r : Row) := Fintype.card (GPath n r)
  have c0 : cnt 0 = fun _ => 1 := funext fun r => by
    let e : GPath 0 r ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨fun _ => r, rfl, fun i => Fin.elim0 i⟩
        left_inv := fun p => Subtype.ext (funext fun i => by rw [show i = 0 from Fin.ext (by have := i.isLt; omega)]; exact p.2.1.symm)
        right_inv := fun _ => rfl }
    simp [cnt, Fintype.card_congr e]
  have cs (n : ℕ) : cnt (n + 1) = step (cnt n) := funext fun r => by
    let e : GPath (n + 1) r ≃ Σ s : {s : Row // BlockOK r s}, GPath n s.1 :=
      { toFun := fun p => ⟨⟨Fin.tail p.1 0, by have hp := p.2.2 (0 : Fin (n + 1)); change BlockOK (p.1 0) (Fin.tail p.1 0) at hp; rwa [p.2.1] at hp⟩,
          ⟨Fin.tail p.1, rfl, fun i => p.2.2 i.succ⟩⟩
        invFun := fun p => ⟨Fin.cons r p.2.1, by simp, fun i => Fin.cases (by simpa [p.2.2.1] using p.1.2) (fun j => by simpa using p.2.2.2 j) i⟩
        left_inv := fun p => Subtype.ext (funext fun i => Fin.cases (by simpa using p.2.1.symm) (fun _ => rfl) i)
        right_inv := fun ⟨⟨s, _⟩, ⟨_, hA, _⟩⟩ => by change _ = s at hA; subst s; rfl }
    dsimp [cnt, step]; rw [Fintype.card_congr e, Fintype.card_sigma]
  have tot (n : ℕ) : a n = ∑ r : Row, cnt n r := by
    let e : {A : Fin (n + 1) → Row // ∀ i : Fin n, BlockOK (A i.castSucc) (A i.succ)} ≃ Σ r : Row, GPath n r :=
      { toFun := fun p => ⟨p.1 0, ⟨p.1, rfl, p.2⟩⟩, invFun := fun p => ⟨p.2.1, p.2.2.2⟩, left_inv := fun _ => rfl, right_inv := fun ⟨r, ⟨_, hA, _⟩⟩ => by subst r; rfl }
    unfold a; rw [Fintype.card_congr e, Fintype.card_sigma]
  have sl (f g : Row → ℕ) : step (fun r => 2 * f r + 6 * g r) = fun r => 2 * step f r + 6 * step g r :=
    funext fun r => by simp only [step, sum_add_distrib, mul_sum]
  have quad : ∀ r : Row, step deg r = 2 * deg r + 6 * act r := by decide +kernel
  have ast : ∀ r : Row, step act r = deg r := by decide +kernel
  have pr : ∀ n, cnt (n + 3) = fun r => 2 * cnt (n + 2) r + 6 * cnt (n + 1) r := fun n => by
    induction n with
    | zero =>
      rw [cs 2, cs 1, cs 0, c0]; change step (step deg) = fun r => 2 * step deg r + 6 * deg r
      rw [congrArg step (funext quad), sl, funext ast]
    | succ n ih =>
      rw [cs (n + 3), ih, sl, ← cs (n + 2), ← cs (n + 1)]; change (fun r => 2 * cnt (n + 3) r + 6 * cnt (n + 2) r) = _; rw [ih]
  refine ⟨by rw [tot, cs 0, c0]; change (∑ r : Row, deg r) = 24; decide +kernel,
    by rw [tot, cs 1, cs 0, c0]; change (∑ r : Row, step deg r) = 90; decide +kernel, fun n hn => ?_⟩
  have h : a (n - 3 + 3) = 2 * a (n - 3 + 2) + 6 * a (n - 3 + 1) := by
    rw [tot, tot, tot, pr, sum_add_distrib, mul_sum, mul_sum]
  rwa [show n - 3 + 3 = n by omega, show n - 3 + 2 = n - 1 by omega, show n - 3 + 1 = n - 2 by omega] at h
