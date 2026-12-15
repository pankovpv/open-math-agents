import OMAStatements.S_mo_356907

open OMA.S_mo_356907

theorem OMA.solution : type_of% @OMA.S_mo_356907.main := by
  have ret (S : A1Site) (F : NisRepresentable S) X x :
      F.pull (S.zeroSec X) (F.pull (S.pr X) x) = x := by
    rw [← F.pull_comp, S.pr_zeroSec, F.pull_id]
  have ch (S : A1Site) (F : NisRepresentable S) :
      IsA1Local F ↔ ∀ X y, F.pull (S.pr X) (F.pull (S.zeroSec X) y) = y :=
    ⟨fun h X y => by obtain ⟨x, rfl⟩ := (h X).2 y; rw [ret],
      fun h X => ⟨fun x y e => by simpa [ret] using congrArg (F.pull (S.zeroSec X)) e,
        fun y => ⟨_, h X y⟩⟩⟩
  have gn (S : A1Site) (F : NisRepresentable S) (h : IsA1Local F)
      {X Y} (f : S.Hom X Y) (hf : A1GenEquiv S f) : IsBijective (F.pull f) := by
    induction hf with
    | id X => exact ⟨fun _ _ e => by simpa [F.pull_id] using e, fun y => ⟨y, F.pull_id y⟩⟩
    | pr X => exact h X
    | zeroSec X => exact ⟨fun _ _ e => by simpa [(ch S F).1 h X] using congrArg (F.pull (S.pr X)) e,
        fun y => ⟨_, ret S F X y⟩⟩
    | comp _ _ a b => exact ⟨fun _ _ e => b.1 _ _ (a.1 _ _ (by simpa [F.pull_comp] using e)),
        fun y => let ⟨x, hx⟩ := a.2 y; let ⟨z, hz⟩ := b.2 x; ⟨z, by rw [F.pull_comp, hz, hx]⟩⟩
  have al (S : A1Site) (A : Type) (a0 : A) (C : ConstantSheafCohomology S A a0)
      (hp : Pi0A1Invariant C) (hv : SmoothWeightZeroVanishing C) : ∀ n, IsA1Local (C.H n) :=
    fun n => (ch S _).2 fun X y => match n with
      | 0 => (C.h0_iso _).injective (funext fun c => by
          have e : C.pi0Map (S.zeroSec X) (C.pi0Map (S.pr X) c) = c :=
            (hp X).1 _ _ (by rw [← C.pi0Map_comp, S.pr_zeroSec, C.pi0Map_id])
          rw [C.h0_nat, C.h0_nat, e])
      | n + 1 => (hv n _ _).trans (hv n _ y).symm
  let S : A1Site := ⟨Unit, fun _ _ => Nat → Nat, fun _ x => x, fun f g x => g (f x),
    fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => (), fun _ => Nat.pred, fun _ => Nat.succ, fun _ => rfl⟩
  let cF (T : Type) (t : T) : NisRepresentable S :=
    ⟨fun _ => T, fun _ => t, fun _ x => x, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  let mkC (H1 : Nat → NisRepresentable S) : ConstantSheafCohomology S Int 0 :=
    ⟨fun | 0 => cF (Unit → Int) (fun _ => 0) | n + 1 => H1 n, fun _ => Unit, fun _ x => x,
      fun _ => rfl, fun _ _ _ => rfl, fun _ => Equiv.refl _, fun _ _ _ => rfl, fun _ _ => rfl⟩
  let C1 := mkC (fun _ => cF Unit ())
  let C2 := mkC (fun _ => cF (Unit → Int) (fun _ => 0))
  let idB {α} : IsBijective (@id α) := ⟨fun _ _ e => e, fun y => ⟨y, rfl⟩⟩
  have h10 : (fun _ : Unit => (1 : Int)) ≠ fun _ => 0 := fun e => by cases congrFun e ()
  exact ⟨ch, @gn, al,
    ⟨S, C1, fun _ => idB, fun _ _ _ => rfl, al S Int 0 C1 (fun _ => idB) (fun _ _ _ => rfl), (), _, h10⟩,
    ⟨S, C2, fun | 0 => fun _ => idB | _ + 1 => fun _ => idB, fun h => h10 (h 0 () _), (), _, h10⟩,
    ⟨S, ⟨fun _ => Nat → Bool, fun _ _ => false, fun f s x => s (f x), fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩,
      fun h => by cases congrFun ((ch S _).1 h () (· == 0)) 0⟩⟩
