import OMAStatements.S_oeis_a121451
import Mathlib

-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
open OMA.S_oeis_a121451

private def G (n : ℕ) : ℕ :=
  if n = 1 ∨ n = 3 then 0 else if n % 2 = 0 then 2 ^ (n / 2) else 5 * 2 ^ ((n - 5) / 2)

private lemma c4 (n : ℕ) : (∃ s, n = 2 * s) ∨ n = 1 ∨ n = 3 ∨ ∃ t, n = 2 * t + 5 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact Or.inl ⟨k, rfl⟩
  · rcases k with _ | _ | k
    · simp
    · simp
    · exact Or.inr (Or.inr (Or.inr ⟨k, by ring⟩))

theorem OMA.solution : type_of% @OMA.S_oeis_a121451.main := fun n _ => by
  have ge : ∀ s, G (2 * s) = 2 ^ s := fun s => by simp [G]; omega
  have go : ∀ t, G (2 * t + 5) = 5 * 2 ^ t := fun t => by simp [G]
  have g13 : G 1 = 0 ∧ G 3 = 0 := by simp [G]
  have gm : ∀ x y, G x * G y ≤ G (x + y) := fun x y => by
    rcases c4 x with ⟨s, rfl⟩ | rfl | rfl | ⟨s, rfl⟩ <;>
      rcases c4 y with ⟨t, rfl⟩ | rfl | rfl | ⟨t, rfl⟩ <;>
      simp only [g13.1, g13.2, mul_zero, zero_mul, Nat.zero_le, ge, go,
        show ∀ s t : ℕ, 2 * s + 2 * t = 2 * (s + t) by intro s t; ring,
        show ∀ s t : ℕ, 2 * s + (2 * t + 5) = 2 * (s + t) + 5 by intro s t; ring,
        show ∀ s t : ℕ, 2 * s + 5 + 2 * t = 2 * (s + t) + 5 by intro s t; ring,
        show ∀ s t : ℕ, 2 * s + 5 + (2 * t + 5) = 2 * (s + t + 5) by intro s t; ring] <;>
      simp only [pow_add] <;> ring_nf <;> omega
  have lg : ∀ x, x % 3 = 2 → x ≤ G x := fun x hx => by
    rcases c4 x with ⟨s, rfl⟩ | rfl | rfl | ⟨t, rfl⟩
    · rw [ge]; rcases s with _ | r; · exact Nat.zero_le _
      have := Nat.lt_two_pow_self (n := r); rw [pow_succ]; omega
    · omega
    · omega
    · rw [go]; have := Nat.lt_two_pow_self (n := t); omega
  have pl : ∀ s : Multiset ℕ, (∀ x ∈ s, x % 3 = 2) → s.prod ≤ G s.sum := fun s h => by
    induction s using Multiset.induction_on with
    | empty => simp [G]
    | cons x t ih =>
      rw [Multiset.prod_cons, Multiset.sum_cons]
      exact (Nat.mul_le_mul (lg x (h x (Multiset.mem_cons_self x t)))
        (ih fun y hy => h y (Multiset.mem_cons_of_mem hy))).trans (gm _ _)
  have la : ∀ m : Multiset ℕ, (∀ x ∈ m, x % 3 = 2) → (∀ {i}, i ∈ m → 0 < i) → m.prod ≤ a m.sum :=
    fun m h hp => by unfold a; refine le_trans ?_ (Finset.le_sup (Finset.mem_univ ⟨m, hp, rfl⟩)); rw [if_pos h]
  show a n = G n
  refine le_antisymm (by
    unfold a; exact Finset.sup_le fun P _ => by
      split_ifs with h
      · simpa [P.parts_sum] using pl P.parts h
      · exact Nat.zero_le _) ?_
  rcases c4 n with ⟨s, rfl⟩ | rfl | rfl | ⟨t, rfl⟩
  · rw [ge]; simpa [Multiset.sum_replicate, smul_eq_mul, mul_comm] using
      la (Multiset.replicate s 2) (by simp [Multiset.mem_replicate]) (by simp [Multiset.mem_replicate])
  · simp [G]
  · simp [G]
  · rw [go]; simpa [Multiset.sum_cons, Multiset.sum_replicate, Multiset.prod_cons,
      Multiset.prod_replicate, smul_eq_mul, mul_comm, add_comm] using
      la (5 ::ₘ Multiset.replicate t 2) (by simp [Multiset.mem_cons, Multiset.mem_replicate])
        (by simp [Multiset.mem_cons, Multiset.mem_replicate])
