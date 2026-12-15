import OMAStatements.S_mo_499216
import Mathlib.Topology.Order.UpperLowerSetTopology
import Mathlib.Topology.Compactness.NhdsKer
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Monoid.Defs

open Set Filter Topology

private abbrev Height := WithUpperSet ℝ
private noncomputable instance : AddCommGroup Height := inferInstanceAs (AddCommGroup ℝ)
private instance : ContinuousAdd Height := ⟨continuous_iff_continuousAt.2 fun p => by
  rw [ContinuousAt, nhds_prod_eq, IsUpperSet.nhds_eq_principal_Ici, IsUpperSet.nhds_eq_principal_Ici,
    IsUpperSet.nhds_eq_principal_Ici, prod_principal_principal]
  exact tendsto_principal_principal.2 fun q hq => add_le_add (α := ℝ) hq.1 hq.2⟩
private instance : WeaklyLocallyCompactSpace Height := ⟨fun z =>
  ⟨Ici z, IsUpperSet.nhdsKer_singleton z ▸ isCompact_singleton.nhdsKer,
    by rw [IsUpperSet.nhds_eq_principal_Ici]; exact Subset.rfl⟩⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499216.main) := by
  intro h
  let _ : TopologicalSpace (Multiplicative (ℝ × Height)) := inferInstanceAs (TopologicalSpace (ℝ × Height))
  let _ : ContinuousMul (Multiplicative (ℝ × Height)) :=
    ⟨(continuous_add : Continuous fun p : (ℝ × Height) × (ℝ × Height) => p.1 + p.2)⟩
  let _ : WeaklyLocallyCompactSpace (Multiplicative (ℝ × Height)) :=
    inferInstanceAs (WeaklyLocallyCompactSpace (ℝ × Height))
  have : NormalSpace (ℝ × Height) := h (Multiplicative (ℝ × Height))
  let R : Set (ℝ × Height) := ⋂ r : ℝ, ({p : ℝ × Height | (p.2 : ℝ) < r} ∪ {p | Real.exp r ≤ p.1})
  have hR : IsClosed R := isClosed_iInter fun r =>
    ((show IsClosed {z : Height | (z : ℝ) < r} from IsUpperSet.isClosed_iff_isLower.2
      fun _ _ hba ha => lt_of_le_of_lt (show (_ : ℝ) ≤ _ from hba) ha).preimage
      continuous_snd).union (isClosed_Ici.preimage continuous_fst)
  have hsep : Disjoint R {p : ℝ × Height | p.1 = 0} := disjoint_left.2 fun p hp hz => by
    rcases mem_iInter.1 hp (p.2 : ℝ) with hh | hh
    · exact lt_irrefl (p.2 : ℝ) hh
    · exact (Real.exp_pos (p.2 : ℝ)).not_ge (hz ▸ hh)
  obtain ⟨U, V, hU, hV, hRU, hBV, hUV⟩ := normal_separation hR (isClosed_singleton.preimage continuous_fst) hsep
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hV.preimage (continuous_id.prodMk continuous_const)) 0 (hBV rfl)
  let x : ℝ := min ε 1 / 2
  have hm : 0 < min ε 1 := lt_min hε zero_lt_one
  have hxV : (x, (0 : Height)) ∈ V := hball (by
    simpa [Real.dist_eq, x, abs_of_pos hm] using (half_lt_self hm).trans_le (min_le_left _ _))
  have hxR : (x, WithUpperSet.toUpperSet (Real.log x)) ∈ R := mem_iInter.2 fun r =>
    if hr : Real.log x < r then Or.inl hr else
      Or.inr ((Real.exp_le_exp.2 (le_of_not_gt hr)).trans (Real.exp_log (half_pos hm)).le)
  have hxU : (x, (0 : Height)) ∈ U := IsUpperSet.isOpen_iff_isUpperSet.1
    (hU.preimage (continuous_const.prodMk continuous_id))
    (show WithUpperSet.toUpperSet (Real.log x) ≤ 0 from
      Real.log_nonpos (half_pos hm).le ((half_le_self hm.le).trans (min_le_right _ _))) (hRU hxR)
  exact disjoint_left.1 hUV hxU hxV
