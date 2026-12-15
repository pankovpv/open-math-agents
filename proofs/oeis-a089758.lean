import OMAStatements.S_oeis_a089758
import Mathlib

-- Credit: @npnelson.

open OMA.S_oeis_a089758

private def S (b c : ℕ) : Set ℕ := {m : ℕ | 0 < m ∧ 3 ∣ m ∧ b < m ∧ Nat.Prime (concat10 m c)}

private noncomputable def st : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 => (sInf (S (st n).1 (st n).2), concat10 (sInf (S (st n).1 (st n).2)) (st n).2)

theorem OMA.solution : type_of% @OMA.S_oeis_a089758.main := by
  let a n := sInf (S (st n).1 (st n).2)
  have hne b c (h3 : c % 3 = 1) (h10 : c % 10 = 1) : (S b c).Nonempty := by
    have hcop : Nat.Coprime c (3 * 10 ^ (Nat.digits 10 c).length) :=
      Nat.Coprime.mul_right (by rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, h3]; rfl)
        (Nat.Coprime.pow_right _ (by rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, h10]; rfl))
    obtain ⟨p, hgt, hp, hmod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq (c + 3 * 10 ^ (Nat.digits 10 c).length * b) (by positivity) hcop
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' (by omega)).1 hmod.symm
    have hbt : b < t := Nat.lt_of_mul_lt_mul_left (show 3 * 10 ^ (Nat.digits 10 c).length * b < _ by omega)
    refine ⟨3 * t, by omega, ⟨t, rfl⟩, by omega, ?_⟩
    rwa [show concat10 (3 * t) c = p by rw [show p = 3 * 10 ^ (Nat.digits 10 c).length * t + c by omega, concat10]; ring]
  have hinv n : (st n).2 % 3 = 1 ∧ (st n).2 % 10 = 1 := by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := (Nat.sInf_mem (hne (st n).1 (st n).2 ih.1 ih.2)).2.1
      have hc0 : (st n).2 ≠ 0 := fun h => by have := ih.1; omega
      obtain ⟨L, hL⟩ := Nat.exists_eq_succ_of_ne_zero fun h =>
        (Nat.digits_ne_nil_iff_ne_zero.2 hc0) (List.length_eq_zero_iff.1 h)
      show concat10 (a n) (st n).2 % 3 = 1 ∧ concat10 (a n) (st n).2 % 10 = 1
      rw [concat10, hL]
      have e1 : a n * 10 ^ (L + 1) = 3 * (k * 10 ^ (L + 1)) := by dsimp only [a]; rw [hk]; ring
      have e2 : a n * 10 ^ (L + 1) = 10 * (a n * 10 ^ L) := by ring
      exact ⟨by rw [e1]; omega, by rw [e2]; omega⟩
  have hmem n : a n ∈ S (st n).1 (st n).2 := Nat.sInf_mem (hne _ _ (hinv n).1 (hinv n).2)
  have hch n : chainVal a n = (st n).2 := by
    induction n with
    | zero => rfl
    | succ n ih => show concat10 (a n) (chainVal a n) = concat10 (a n) (st n).2; rw [ih]
  have hbnd n m (hm : 0 < m) : (∀ i < n, a i < m) ↔ (st n).1 < m := by
    induction n with
    | zero => exact ⟨fun _ => hm, fun _ _ hi => by omega⟩
    | succ n ih =>
      exact ⟨fun h => h n (Nat.lt_succ_self n), fun h i hi =>
        (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (fun h1 => ih.2 ((hmem n).2.2.1.trans h) i h1) (· ▸ h)⟩
  refine ⟨a, fun n => ⟨?_, fun m ⟨h0, h3, hall, hp⟩ => Nat.sInf_le ⟨h0, h3, (hbnd n m h0).1 hall, hch n ▸ hp⟩⟩⟩
  obtain ⟨h0, h3, hb, hp⟩ := hmem n
  exact ⟨h0, h3, (hbnd n _ h0).2 hb, (hch n).symm ▸ hp⟩
