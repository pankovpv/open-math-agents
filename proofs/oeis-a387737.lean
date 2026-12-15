import OMAStatements.S_oeis_a387737
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Int.Interval

/-! Adding i − (r−1−i) to smaller part i opens two places between
adjacent parts. Reversing the indices pairs opposite displacements,
so that their sum is zero. The exceptional case is a balanced two-part
partition. -/

open Finset OMA.S_oeis_a387737
theorem OMA.solution : type_of% @OMA.S_oeis_a387737.main := by
  intro n hn
  let off {r : ℕ} (i : Fin r) : ℤ := (i.val : ℤ) - (i.rev.val : ℤ)
  have hoff {r : ℕ} (i : Fin r) : off i = 2 * (i.val : ℤ) + 1 - r := by
    have := i.isLt; change (i.val : ℤ) - ((r - (i.val + 1) : ℕ) : ℤ) = _; omega
  have hsum (r : ℕ) : ∑ i : Fin r, off i = 0 := by
    simp only [off, sum_sub_distrib]
    have e := Equiv.sum_comp (Fin.revPerm (n := r)) (fun i : Fin r => (i.val : ℤ))
    change (∑ i : Fin r, (i.rev.val : ℤ)) = _ at e; omega
  have hci {P : (Fin 1 → ℤ) → Prop} {h : ℤ} (hp : ∀ f, P f ↔ f 0 ∈ Icc (2 : ℤ) h) :
      Nat.card {f // P f} = (h + 1 - 2).toNat := by
    rw [Nat.card_congr (Equiv.mk (fun f => ⟨f.1 0, (hp f.1).1 f.2⟩)
      (fun (v : Icc (2 : ℤ) h) => ⟨fun _ => v.1, (hp _).2 v.2⟩)
      (fun f => Subtype.ext <| funext fun i => congrArg f.1 (Subsingleton.elim 0 i))
      fun _ => rfl), Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc]
  calc (∑ r ∈ range n, countA n r) = ∑ r ∈ range n, (countB n r + if r = 1 then 1 else 0) := by
        refine sum_congr rfl fun r _ => ?_
        rcases r with _ | _ | r
        · simp only [show (0 : ℕ) ≠ 1 by omega, ↓reduceIte, add_zero]
          refine Nat.card_congr (Equiv.subtypeEquivRight fun f => ?_)
          have hm : Monotone f := fun i => Fin.elim0 i
          simp [A, B, largest, hm]; omega
        · simp only [↓reduceIte]
          have hA : countA n 1 = ((n : ℤ) / 2 + 1 - 2).toNat := hci fun f => by
            have hm : Monotone f := fun i j _ => by rw [Subsingleton.elim i j]
            simp [A, largest, Fin.forall_fin_one, hm]; omega
          have hB : countB n 1 = (((n : ℤ) - 2) / 2 + 1 - 2).toNat := hci fun f => by
            simp [B, largest, Fin.forall_fin_one]; omega
          change countA n 1 = countB n 1 + 1
          omega
        · simp only [show r + 2 ≠ 1 by omega, ↓reduceIte, add_zero]
          refine Nat.card_congr ⟨fun f => ⟨fun i => f.1 i + off i, ?_⟩,
            fun g => ⟨fun i => g.1 i - off i, ?_⟩,
            fun f => Subtype.ext <| funext fun i => add_sub_cancel_right _ _,
            fun g => Subtype.ext <| funext fun i => sub_add_cancel _ _⟩
          · obtain ⟨hL, hmin, hmono, hsm⟩ := f.2
            have es : ∑ i, (f.1 i + off i) = ∑ i, f.1 i := by rw [sum_add_distrib, hsum, add_zero]
            have eL : largest n (fun i => f.1 i + off i) = largest n f.1 := by simp only [largest, es]
            rw [B, es, eL]
            refine ⟨by omega, fun i => by have := hmin i; rw [hoff]; omega,
              fun i j hij => by have := hmono hij; rw [hoff, hoff]; omega, fun i => ?_, hsm⟩
            let : Nontrivial (Fin (r + 2)) := Fin.nontrivial_iff_two_le.mpr (by omega)
            obtain ⟨j, hji⟩ := exists_ne i
            have hadd := add_le_sum (s := univ) (f := f.1) (fun k _ => by have := hmin k; omega)
              (mem_univ i) (mem_univ j) hji.symm
            have := hmin j; have := i.isLt; rw [hoff]; omega
          · obtain ⟨hL, hmin, hgap, _, hsm⟩ := g.2
            have es : ∑ i, (g.1 i - off i) = ∑ i, g.1 i := by rw [sum_sub_distrib, hsum, sub_zero]
            have eL : largest n (fun i => g.1 i - off i) = largest n g.1 := by simp only [largest, es]
            let z : Fin (r + 2) := ⟨0, by omega⟩
            have low (i : Fin (r + 2)) : (r + 2 : ℕ) + 1 ≤ g.1 i - off i := by
              have := hgap z i (Nat.zero_le _); have := hmin z; have hz : (z.val : ℤ) = 0 := rfl
              rw [hoff]; omega
            rw [A, eL, es]
            refine ⟨?_, low, fun i j hij => by dsimp only; have := hgap i j hij; rw [hoff, hoff]; omega, hsm⟩
            have hzs := single_le_sum (s := univ) (f := fun i => g.1 i - off i)
              (fun k _ => by have := low k; omega) (mem_univ z)
            rw [es] at hzs; have := low z; omega
      _ = _ := by rw [sum_add_distrib]; simp [show 1 < n by omega]
