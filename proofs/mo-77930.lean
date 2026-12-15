import OMAStatements.S_mo_77930

open NumberField Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_77930.main := by
  intro K _ _ p hp hp0
  have hpMax : p.IsMaximal := hp.isMaximal hp0
  obtain ⟨a, ha, ha2⟩ := SetLike.exists_of_lt (Ideal.pow_lt_self p hp0 hp.ne_top 2 le_rfl)
  have hirr : Irreducible (X ^ 2 - C (a : K)) := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [natDegree_X_pow_sub_C]; norm_num) fun x hx => ?_
    have hx2 : x ^ 2 = (a : K) := by simpa [IsRoot, sub_eq_zero] using hx
    let xI : 𝓞 K := ⟨x, IsIntegral.of_pow two_pos (hx2 ▸ a.isIntegral_coe)⟩
    have hxI2 : xI ^ 2 = a := RingOfIntegers.ext hx2
    exact ha2 (hxI2 ▸ Ideal.pow_mem_pow (hp.mem_of_pow_mem 2 (hxI2.symm ▸ ha)) 2)
  have : Fact (Irreducible (X ^ 2 - C (a : K))) := ⟨hirr⟩
  let L := AdjoinRoot (X ^ 2 - C (a : K))
  have : Module.Finite K L := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have : NumberField L := NumberField.of_module_finite K L
  have hdeg : Module.finrank K L = 2 := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]
  have hroot : (AdjoinRoot.root (X ^ 2 - C (a : K)) : L) ^ 2 = algebraMap K L (a : K) :=
    root_X_pow_sub_C_pow 2 (a : K)
  let r : 𝓞 L := ⟨AdjoinRoot.root (X ^ 2 - C (a : K)), IsIntegral.of_pow two_pos (hroot ▸ a.isIntegral_coe.algebraMap)⟩
  have hr : r ^ 2 = algebraMap (𝓞 K) (𝓞 L) a := RingOfIntegers.ext (by
    change algebraMap (𝓞 L) L (r ^ 2) = algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) a)
    rw [map_pow, ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L, IsScalarTower.algebraMap_apply (𝓞 K) K L]
    exact hroot)
  let f := algebraMap (𝓞 K) (𝓞 L)
  obtain ⟨P, hP, hOver⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
  have hcomap : P.comap f = p := hOver.over.symm
  have hle : p.map f ≤ P := Ideal.map_le_iff_le_comap.2 hcomap.ge
  have hr2 : f a ∈ P ^ 2 := hr ▸ Ideal.pow_mem_pow (hP.isPrime.mem_of_pow_mem 2 (hr.symm ▸ hle (Ideal.mem_map_of_mem f ha))) 2
  have hspan : p = Ideal.span {a} ⊔ p ^ 2 := by
    obtain ⟨q, hq⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem p).2 ha)
    have htop : p ⊔ q = ⊤ := by_contra fun h => ha2 (by
      rw [pow_two]; exact Ideal.mul_mono_right (hpMax.eq_of_le h le_sup_left ▸ le_sup_right)
        (hq ▸ Ideal.mem_span_singleton_self a))
    calc p = p * ⊤ := (Ideal.mul_top p).symm
      _ = p * (p ⊔ q) := by rw [htop]
      _ = Ideal.span {a} ⊔ p ^ 2 := by rw [Ideal.mul_sup, ← hq, pow_two, sup_comm]
  refine ⟨L, inferInstance, inferInstance, inferInstance, hdeg, P, hP.isPrime, hcomap, ?_⟩
  rw [hspan, Ideal.map_sup, Ideal.map_pow, Ideal.map_span, Set.image_singleton]
  exact sup_le ((Ideal.span_singleton_le_iff_mem _).2 hr2) (by
    rw [pow_two (Ideal.map f p), pow_two P]; exact Ideal.mul_mono hle hle)
