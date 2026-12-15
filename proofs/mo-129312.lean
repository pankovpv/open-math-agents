import OMAStatements.S_mo_129312

open Matrix OMA.S_mo_129312

theorem OMA.solution : type_of% @OMA.S_mo_129312.main := by
  intro N lam w Ω hA
  let _ : NormedRing (Matrix (Fin N) (Fin N) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℝ) := Matrix.linftyOpNormedAlgebra
  have hdet : IsUnit (sysMat lam Ω).det := isUnit_iff_ne_zero.mpr hA
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  let Lof : (Fin N → Fin N → ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  let Lw : Matrix (Fin N) (Fin N) ℝ →L[ℝ] (Fin N → ℝ) :=
    LinearMap.toContinuousLinearMap
      ⟨⟨(· *ᵥ w), fun M M' => add_mulVec M M' w⟩, fun c M => smul_mulVec c M w⟩
  let R' := Lw.comp ((-ContinuousLinearMap.mulLeftRight ℝ _ (↑u⁻¹ : Matrix (Fin N) (Fin N) ℝ) ↑u⁻¹).comp Lof)
  have hR : HasFDerivAt (fixedPt lam w) R' Ω := by
    have h1 : HasFDerivAt (sysMat lam) Lof Ω := (Lof.hasFDerivAt (x := Ω)).add_const _
    have h2 : HasFDerivAt Ring.inverse
        (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin N) (Fin N) ℝ) ↑u⁻¹ ↑u⁻¹) (sysMat lam Ω) := by
      rw [← hu]; exact hasFDerivAt_ringInverse u
    have h3 := Lw.hasFDerivAt.comp Ω (h2.comp Ω h1)
    rwa [show ⇑Lw ∘ Ring.inverse ∘ sysMat lam = fixedPt lam w from
      funext fun Ω' => by simp [fixedPt, Lw, nonsing_inv_eq_ringInverse]] at h3
  have hri i : HasFDerivAt (fun Ω' => fixedPt lam w Ω' i) ((ContinuousLinearMap.proj i).comp R') Ω :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).hasFDerivAt.comp Ω hR
  have hq : HasFDerivAt (q lam w) _ Ω :=
    (HasFDerivAt.sum (u := Finset.univ) fun i _ =>
      ((hri i).mul (hri i)).sub ((hri i).const_mul (w i))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by simp [q, dotProduct, Finset.sum_sub_distrib])
  refine ⟨?_, hq.differentiableAt, fun H => ?_⟩
  · show w - sysMat lam Ω *ᵥ ((sysMat lam Ω)⁻¹ *ᵥ w) = 0
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec, sub_self]
  · set r := fixedPt lam w Ω
    set B := (sysMat lam Ω)⁻¹
    set v := Matrix.of H *ᵥ r
    have hinv : (↑u⁻¹ : Matrix (Fin N) (Fin N) ℝ) = B := by
      dsimp [B]; rw [nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
    have hR' : R' H = -(B *ᵥ v) := by
      show (-((↑u⁻¹ : Matrix (Fin N) (Fin N) ℝ) * Matrix.of H * (↑u⁻¹ : Matrix (Fin N) (Fin N) ℝ))) *ᵥ w = _
      rw [hinv, neg_mulVec, mulVec_mulVec, ← mulVec_mulVec]; rfl
    rw [hq.fderiv]
    simp only [_root_.sum_apply, _root_.sub_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hR', smul_eq_mul]
    trans -(((2 : ℝ) • r - w) ⬝ᵥ (B *ᵥ v))
    · simp only [dotProduct, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rw [dotProduct_mulVec, ← mulVec_transpose]
      simp only [gradQ, dotProduct, v, r, B, mulVec, of_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_neg_distrib]; ring
