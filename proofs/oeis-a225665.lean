import OMAStatements.S_oeis_a225665
import Mathlib

open OMA.S_oeis_a225665

private lemma hb (n : ℕ) : histogram (bump n []) = [n, 1] := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (bump 0) ih

private lemma hz (k : ℕ) : histogram (List.replicate (k + 1) 0) = [k + 1] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ]; exact congrArg (bump 0) ih

private lemma dp (k : ℕ) : Nat.digits 16 (16 ^ k) = List.replicate k 0 ++ [1] := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.digits_def' (by decide) (by positivity), pow_succ, Nat.mul_mod_left,
      Nat.mul_div_left _ (by decide), ih]; rfl

private lemma s1 (k : ℕ) : histogram (hexadecimal (16 ^ (k + 1))) = [k + 1, 1] := by
  rw [hexadecimal, if_neg (by positivity), dp]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.reverse_replicate]
  exact congrArg (bump 1) (hz k)

private lemma s2 (n : ℕ) : histogram (histogram [n + 2, 1]) = [n + 1, 2] := by
  change bump 0 (bump 1 (histogram (bump n []))) = _; rw [hb]; rfl

private lemma s3 (n : ℕ) : histogram (histogram [n + 3, 2]) = [n + 2, 2] := by
  change bump 0 (bump 0 (bump 1 (histogram (bump n [])))) = _; rw [hb]; rfl

private lemma desc (i : ℕ) : histogram^[2 * i] [i + 3, 2] = [3, 2] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show 2 * (i + 1) = 2 * i + 2 by ring, Function.iterate_add_apply]
    exact (congrArg (histogram^[2 * i]) (s3 (i + 1))).trans ih

private lemma reach (i : ℕ) : histogram^[2 * (i + 2)] (hexadecimal (16 ^ (i + 4))) = [0, 0, 1, 1] := by
  rw [show 2 * (i + 2) = 1 + (2 * i + (2 + 1)) by ring, Function.iterate_add_apply,
    Function.iterate_add_apply, Function.iterate_add_apply]
  change histogram (histogram^[2 * i] (histogram (histogram (histogram (hexadecimal (16 ^ (i + 3 + 1))))))) = _
  rw [s1, s2, desc]; rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a225665.main) := fun hfin =>
  Set.infinite_of_injective_forall_mem (f := fun i : ℕ => 16 ^ (i + 4))
    (fun a b h => by have := Nat.pow_right_injective (by decide : 2 ≤ 16) h; omega)
    (fun i => show oddPreperiod _ from ⟨i + 2, by change histogram^[6] _ ≠ _ ∧ histogram^[6] (histogram _) = histogram _; rw [reach]; decide⟩)
    hfin
