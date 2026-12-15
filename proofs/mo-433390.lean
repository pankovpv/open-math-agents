import OMAStatements.S_mo_433390
import Mathlib

open scoped TensorProduct
open TensorProduct

private lemma hchar.{w1, w2} (p : ℕ) [hp : Fact p.Prime] (R : Type w1) [CommRing R] [CharP R p]
    (A : Type w2) [CommRing A] [Algebra R A] [Nontrivial A] : CharP A p := by
  rcases hp.out.eq_one_or_self_of_dvd _ ((ringChar.spec A p).1 (by
    rw [← map_natCast (algebraMap R A), CharP.cast_eq_zero, map_zero])) with h | h
  · exact absurd h CharP.ringChar_ne_one
  · exact h ▸ ringChar.charP A

theorem OMA.solution : type_of% @OMA.S_mo_433390.main := by
  intro p hp R _ _ S _ _
  let _ : Algebra R (PerfectClosure R p) := (PerfectClosure.of R p).toAlgebra
  set f : S →+* S ⊗[R] PerfectClosure R p := Algebra.TensorProduct.includeLeftRingHom
  apply PrimeSpectrum.isHomeomorph_comap
  · intro x
    rcases subsingleton_or_nontrivial (S ⊗[R] PerfectClosure R p) with _ | _
    · exact ⟨1, one_pos, 0, Subsingleton.elim _ _⟩
    have := hchar p R (S ⊗[R] PerfectClosure R p)
    suffices ∃ m : ℕ, x ^ p ^ m ∈ f.range by
      obtain ⟨m, hm⟩ := this; exact ⟨p ^ m, pow_pos hp.out.pos m, hm⟩
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp [f]⟩
    | tmul s r =>
      induction r using PerfectClosure.induction_on with
      | _ q =>
        obtain ⟨n, r0⟩ := q
        refine ⟨n, algebraMap R S r0 * s ^ p ^ n, ?_⟩
        rw [Algebra.TensorProduct.tmul_pow, PerfectClosure.mk_pow]
        have key : ∀ k (x : R), PerfectClosure.mk R p (k, x ^ p ^ k) = PerfectClosure.mk R p (0, x) := by
          intro k; induction k with
          | zero => simp
          | succ k ih => intro x; rw [pow_succ, pow_mul, PerfectClosure.mk_succ_pow, ih]
        rw [key, show PerfectClosure.mk R p (0, r0) = algebraMap R (PerfectClosure R p) r0 from rfl]
        change (algebraMap R S r0 * s ^ p ^ n) ⊗ₜ[R] (1 : PerfectClosure R p) = _
        rw [← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
      refine ⟨a + b, ?_⟩
      rw [add_pow_char_pow]
      exact f.range.add_mem (by rw [pow_add, pow_mul]; exact f.range.pow_mem ha _)
        (by rw [add_comm, pow_add, pow_mul]; exact f.range.pow_mem hb _)
  · intro s hs
    rw [RingHom.mem_ker] at hs; rw [mem_nilradical]
    rcases subsingleton_or_nontrivial S with _ | _
    · exact ⟨1, Subsingleton.elim _ _⟩
    have := hchar p R S
    let φ := (PerfectClosure.of S p).comp (algebraMap R S)
    let _ : Algebra R (PerfectClosure S p) := φ.toAlgebra
    let A1 : S →ₐ[R] PerfectClosure S p := { PerfectClosure.of S p with commutes' := fun _ => rfl }
    have hg0 : ∀ r, PerfectClosure.lift R p (PerfectClosure S p) φ (PerfectClosure.of R p r) = φ r :=
      fun r => congrArg (fun h : R →+* _ => h r) ((PerfectClosure.lift R p (PerfectClosure S p)).left_inv φ)
    let A2 : PerfectClosure R p →ₐ[R] PerfectClosure S p :=
      { PerfectClosure.lift R p (PerfectClosure S p) φ with commutes' := hg0 }
    have h1 : PerfectClosure.of S p s = 0 := by
      have h := congrArg (Algebra.TensorProduct.productMap A1 A2) hs
      simpa [f, A1] using h
    rw [PerfectClosure.of_apply, ← PerfectClosure.mk_zero, PerfectClosure.mk_eq_iff] at h1
    obtain ⟨z, hz⟩ := h1
    refine ⟨p ^ z, ?_⟩
    simpa [iterate_frobenius] using hz
