import OMAStatements.S_oeis_a229608
import Mathlib

open OMA.S_oeis_a229608

private def bnx (p : ℕ) : ℕ :=
  if p ≤ 65 then 2 * p + 1 + ((List.range (2 * p)).find? fun i => (2 * p + 1 + i).Prime).getD 1 else 200

private def L : List ℕ := [2, 3, 13, 19, 31, 43, 53, 61, 71, 73, 101, 103, 109, 113]
private def rows (m : ℕ) : List ℕ := (L.take m).flatMap fun s => List.iterate bnx s 8

set_option maxRecDepth 100000 in
private lemma check : ∀ m < 14,
    let r := L.getD m 0; let R := rows m
    (r.Prime && decide (r ≤ 131) && R.all (· ≠ r) && (List.range r).all fun n => !n.Prime || n ∈ R) = true := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a229608.main) := by
  have hgt p : 2 * p < nextp p := by
    obtain ⟨q, _, hq⟩ := Nat.exists_infinite_primes (2 * p + 1)
    exact (Nat.sInf_mem (s := {q : ℕ | q.Prime ∧ 2 * p < q}) ⟨q, hq, by omega⟩).2
  have hnx p : nextp p = 2 * p + 1 + ((List.range (2 * p)).find? fun i => (2 * p + 1 + i).Prime).getD 1 := by
    have hm := Nat.sInf_mem (s := {q : ℕ | q.Prime ∧ 2 * p < q})
      (let ⟨q, _, hq⟩ := Nat.exists_infinite_primes (2 * p + 1); ⟨q, hq, by omega⟩)
    rcases p.eq_zero_or_pos with rfl | hp
    · exact le_antisymm (Nat.sInf_le ⟨Nat.prime_two, by norm_num⟩) hm.1.two_le
    obtain ⟨q, hq, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * p) (by omega)
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2
      ⟨q - 2 * p - 1, List.mem_range.2 (by omega), by
        show decide _ = true; rw [show 2 * p + 1 + (q - 2 * p - 1) = q by omega]; exact decide_eq_true hq⟩ :
      ((List.range (2 * p)).find? fun i => (2 * p + 1 + i).Prime).isSome)
    obtain ⟨h3, i, hi, rfl, hlt⟩ := List.find?_eq_some_iff_getElem.1 ht
    rw [ht, Option.getD_some]; simp only [List.getElem_range] at h3 hlt ⊢
    have hg := hgt p
    refine le_antisymm (Nat.sInf_le ⟨by simpa using h3, by omega⟩) (not_lt.1 fun h => ?_)
    have := hlt (nextp p - 2 * p - 1) (by omega)
    simp [show 2 * p + 1 + (nextp p - 2 * p - 1) = nextp p by omega] at this
    exact this hm.1
  have hch s k : ∀ q ≤ 131, chain s k = q ↔ bnx^[k] s = q := by
    induction k with
    | zero => intro _ _; exact Iff.rfl
    | succ k ih =>
      intro q hq; rw [chain, Function.iterate_succ_apply']
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := hgt (chain s k); rw [(ih _ (by omega)).1 rfl, bnx, if_pos (by omega), ← hnx]; exact h
      · have h65 : bnx^[k] s ≤ 65 := by by_contra hb; rw [bnx, if_neg hb] at h; omega
        rw [bnx, if_pos h65, ← hnx] at h; rw [(ih _ (by omega)).2 rfl]; exact h
  have hlow s k : 2 ^ k * s ≤ chain s k := by
    induction k with | zero => simp [chain] | succ k ih => have := hgt (chain s k); rw [chain, pow_succ]; nlinarith
  have hst : ∀ m ≤ 14, starts m = L.take m := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm; have e := ih (by omega)
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := by simpa using check m (by omega)
      have hr : sInf {q : ℕ | q.Prime ∧ ∀ s ∈ starts m, ∀ k, chain s k ≠ q} = L[m]?.getD 0 := by
        have hin : L[m]?.getD 0 ∈ {q : ℕ | q.Prime ∧ ∀ s ∈ starts m, ∀ k, chain s k ≠ q} := by
          refine ⟨h1, fun s hs k hk => ?_⟩; rw [e] at hs
          have hs2 : 2 ≤ s := (by decide : ∀ s ∈ L, 2 ≤ s) s (List.mem_of_mem_take hs)
          have hk8 : k < 8 := by
            by_contra hk8
            have := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.1 hk8)) hs2
            have := hlow s k; omega
          exact h3 _ (List.mem_flatMap.2 ⟨s, hs, List.mem_iterate.2 ⟨k, hk8, ((hch s k _ h2).1 hk).symm⟩⟩) rfl
        refine le_antisymm (Nat.sInf_le hin) (not_lt.1 fun h => ?_)
        have hm' := Nat.sInf_mem ⟨_, hin⟩
        generalize sInf {q : ℕ | q.Prime ∧ ∀ s ∈ starts m, ∀ k, chain s k ≠ q} = x at h hm'
        obtain ⟨s, hs, hk⟩ := List.mem_flatMap.1 ((h4 x h).resolve_left (not_not.2 hm'.1))
        obtain ⟨k, -, hk⟩ := List.mem_iterate.1 hk
        exact hm'.2 s (e ▸ hs) k ((hch s k x (by omega)).2 hk.symm)
      rw [starts, hr, e, List.take_add_one, List.getElem?_eq_getElem (show m < L.length by simp [L]; omega)]; rfl
  rintro ⟨-, h, -⟩
  have h14 := h 14 (by norm_num)
  rw [show T 14 1 = 113 by rw [T, hst 14 le_rfl]; rfl, A193507] at h14
  by_cases hS : ({p : ℕ | p.Prime ∧ ∀ x : ℕ, x.Prime → p ≤ x → 14 ≤ Nat.primeCounting x - Nat.primeCounting (x / 2)} : Set ℕ).Nonempty
  · have := (Nat.sInf_mem hS).2 127 (by norm_num) (by omega); revert this; decide +kernel
  · rw [Set.not_nonempty_iff_eq_empty.1 hS] at h14; simp at h14
