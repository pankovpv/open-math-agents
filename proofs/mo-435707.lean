import OMAStatements.S_mo_435707

open OMA.S_mo_435707 Quiver

private def pw {V : Type*} [Quiver V] {a : V} (p : Path a a) : ℕ → Path a a
  | 0 => Path.nil
  | n + 1 => (pw p n).comp p

private theorem part1 (V : Type*) [Finite V] [Quiver V] [∀ a b : V, Subsingleton (a ⟶ b)] :
    FiniteDimensional ℂ (PathSpace V) ↔ ∀ (a : V) (p : Path a a), p.length = 0 := by
  have hfd : FiniteDimensional ℂ (PathSpace V) ↔ Finite (Σ a b : V, Path a b) :=
    ⟨fun _ => Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℂ)), fun _ => inferInstance⟩
  refine hfd.trans ⟨?_, ?_⟩
  · intro _ a p
    by_contra hp
    have hlen : ∀ n, (pw p n).length = n * p.length := fun n => by
      induction n with
      | zero => simp [pw]
      | succ n ih => simp [pw, Path.length_comp, ih, Nat.succ_mul]
    have hinj : Function.Injective (fun n : ℕ => (⟨a, a, pw p n⟩ : Σ a b : V, Path a b)) := fun n m h =>
      Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hp)
        (by simpa [hlen] using congrArg (fun x : Σ a b : V, Path a b => x.2.2.length) h)
    have := Finite.of_injective _ hinj
    exact not_finite ℕ
  · intro hcyc
    let R (c b : V) := ∃ p : Path c b, 0 < p.length
    have : IsTrans V R := ⟨fun _ _ _ ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p.comp q, by rw [Path.length_comp]; omega⟩⟩
    have : Std.Irrefl R := ⟨fun a ⟨p, hp⟩ => by have := hcyc a p; omega⟩
    have key : ∀ b : V, Finite (Σ a : V, Path a b) := fun b =>
      (Finite.wellFounded_of_trans_of_irrefl R).induction (C := fun b => Finite (Σ a : V, Path a b)) b fun b ih => by
        have : ∀ c : {c : V // Nonempty (c ⟶ b)}, Finite (Σ a : V, Path a c.1) := fun c =>
          ih c.1 (c.2.elim fun e => ⟨Path.nil.cons e, Nat.succ_pos _⟩)
        refine Finite.of_surjective
          (fun o : Option (Σ c : {c : V // Nonempty (c ⟶ b)}, (Σ a : V, Path a c.1) × (c.1 ⟶ b)) =>
            match o with | none => ⟨b, Path.nil⟩ | some ⟨_, x, e⟩ => ⟨x.1, x.2.cons e⟩) ?_
        rintro ⟨a, p⟩; cases p with
        | nil => exact ⟨none, rfl⟩
        | cons p e => exact ⟨some ⟨⟨_, ⟨e⟩⟩, ⟨a, p⟩, e⟩, rfl⟩
    exact Finite.of_surjective (fun x : Σ b a : V, Path a b => ⟨x.2.1, x.1, x.2.2⟩)
      fun ⟨a, b, p⟩ => ⟨⟨b, a, p⟩, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_435707.main := by
  have ss : ∀ p : Prop, Subsingleton (PLift p) := fun _ => ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩
  refine ⟨fun V _ _ _ => part1 V, fun x y => ?_, fun h => ?_, ?_⟩
  · show (Nonempty (PLift (x + 1 = y)) ∨ Nonempty (PLift (y + 1 = x))) ↔
      (Nonempty (PLift (x < y ∧ (x + 1 = y ∨ y + 1 = x))) ∨ Nonempty (PLift (y < x ∧ (y + 1 = x ∨ x + 1 = y))))
    simp only [nonempty_plift, nonempty_prop]; revert x y; decide
  · have h1 := (@part1 (Fin 4) _ cyclicSquare (fun _ _ => ss _)).1 h
    have h2 := h1 0 (@Path.cons _ cyclicSquare 0 3 0
      (@Path.cons _ cyclicSquare 0 2 3 (@Path.cons _ cyclicSquare 0 1 2
        (@Path.cons _ cyclicSquare 0 0 1 (@Path.nil _ cyclicSquare 0)
          ⟨by decide⟩) ⟨by decide⟩) ⟨by decide⟩) ⟨by decide⟩)
    exact Nat.succ_ne_zero _ h2
  · refine (@part1 (Fin 4) _ orderedSquare (fun _ _ => ss _)).2 fun a p => by_contra fun hp => ?_
    have hlt : ∀ {a b : Fin 4} (p : @Path _ orderedSquare a b), a ≤ b ∧ (0 < @Path.length _ orderedSquare a b p → a < b) := by
      intro a b p; induction p with
      | nil => exact ⟨le_rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩
      | cons p e ih => exact ⟨(lt_of_le_of_lt ih.1 e.down.1).le, fun _ => lt_of_le_of_lt ih.1 e.down.1⟩
    exact lt_irrefl a ((hlt p).2 (Nat.pos_of_ne_zero hp))
