import OMAStatements.S_oeis_a363409
import Mathlib

/-!
Peter Bala, OEIS A363409. First Lean proof in #48379, shortened in #68468.
https://oeis.org/A363409
-/

open OMA.S_oeis_a363409 Finset
open scoped QuadraticAlgebra

private abbrev Q (R : Type) [CommRing R] := QuadraticAlgebra R (-2) 0
private def blk (R : Type) [CommRing R] (n : ℕ) : Q R := ∏ k ∈ range n, ⟨1, k⟩

private lemma val_ (n : ℕ) : a n = ((blk ℤ (n + 1)).re : ℝ) := by
  let z := (Real.sqrt 2 : ℂ) * Complex.I
  have hz : z * z = -2 := by
    dsimp [z]; rw [mul_mul_mul_comm, Complex.I_mul_I, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  let f : Q ℤ →ₐ[ℤ] ℂ := QuadraticAlgebra.lift ⟨z, by simpa using hz⟩
  have h : f (blk ℤ (n + 1)) = ∏ k ∈ range (n + 1), (1 + (k : ℂ) * Real.sqrt 2 * Complex.I) := by
    rw [blk, map_prod]; exact prod_congr rfl fun k _ => by simp [f, QuadraticAlgebra.lift, z, mul_assoc]
  rw [show range (n + 1) = insert 0 (Icc 1 n) by ext; simp; omega, prod_insert (by simp)] at h
  unfold a; simpa [f, QuadraticAlgebra.lift, z] using congrArg Complex.re h.symm

private lemma cb (p n : ℕ) : blk (ZMod p) n = ⟨((blk ℤ n).re : ZMod p), ((blk ℤ n).im : ZMod p)⟩ := by
  induction n with
  | zero => ext <;> simp [blk]
  | succ n ih => simp only [blk, prod_range_succ] at ih ⊢; rw [ih]; ext <;> simp

private lemma sh (p n : ℕ) : (blk (ZMod p) (p + n)).re = (blk (ZMod p) p).re * (blk (ZMod p) n).re := by
  have rf : star (blk (ZMod p) (p + 1)) = blk (ZMod p) (p + 1) := by
    unfold blk; rw [star_prod, ← prod_range_reflect _ (p + 1)]
    exact prod_congr rfl fun k hk => by simp [Nat.cast_sub (show k ≤ p by simpa using mem_range.mp hk)]
  have hh : -(blk (ZMod p) p).im = (blk (ZMod p) p).im := by
    have := congrArg QuadraticAlgebra.im rf
    rw [QuadraticAlgebra.im_star] at this
    simpa [blk, prod_range_succ] using this
  rw [show blk (ZMod p) (p + n) = blk (ZMod p) p * blk (ZMod p) n by simp [blk, prod_range_add],
    QuadraticAlgebra.re_mul]
  linear_combination (blk (ZMod p) n).im * hh

theorem OMA.solution : type_of% @OMA.S_oeis_a363409.main := by
  have bl : ∀ p k r, (blk (ZMod p) (k * p + r)).re = (blk (ZMod p) p).re ^ k * (blk (ZMod p) r).re := fun p k r => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, Nat.add_right_comm (k * p) p r, Nat.add_comm _ p, sh, ih, pow_succ]; ring
  have ft : ∀ p, TypeOne p ↔ p.Prime ∧ ∀ n ≤ p, (blk (ZMod p) n).re ≠ 0 := fun p => by
    have aux (n : ℕ) : (blk (ZMod p) (n + 1)).re = 0 ↔ ∃ q : ℤ, a n = p * q := by
      rw [cb, val_, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact exists_congr fun _ => by norm_cast
    refine and_congr_right fun hp => ?_
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨fun h n _ => by cases n with | zero => simp [blk] | succ n => exact mt (aux n).mp (h n),
      fun h n => mt (aux n).mpr ?_⟩
    rw [← Nat.div_add_mod' (n + 1) p, bl]
    exact mul_ne_zero (pow_ne_zero _ (h p le_rfl)) (h _ (Nat.mod_lt _ hp.pos).le)
  ext p; change TypeOne p ∧ p ≤ 101 ↔ _; rw [ft]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases h : p ≤ 101
  · simp only [h, and_true]; revert p; decide +kernel
  · omega
