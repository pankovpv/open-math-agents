import OMAStatements.S_mo_240266

open Set Relation

theorem OMA.solution : type_of% @OMA.S_mo_240266.main := by
  classical
  intro X _ ι _ _ C hC
  let adj (a b : ι) := (closure (C a) ∩ C b).Nonempty ∨ (C a ∩ closure (C b)).Nonempty
  constructor
  · intro hconn i j; by_contra hnot
    let A := {k | ReflTransGen adj i k}; let B := {k | ¬ ReflTransGen adj i k}
    let SA := ⋃ k ∈ A, C k; let SB := ⋃ k ∈ B, C k
    have hclA : closure SA = ⋃ k ∈ A, closure (C k) := (toFinite A).closure_biUnion C
    have hclB : closure SB = ⋃ k ∈ B, closure (C k) := (toFinite B).closure_biUnion C
    have hSA : SA ⊆ (closure SB)ᶜ := fun x hxA hxclB => by
      rw [hclB] at hxclB
      rcases mem_iUnion₂.1 hxA with ⟨a, ha, hxa⟩; rcases mem_iUnion₂.1 hxclB with ⟨b, hb, hxb⟩
      exact hb (ha.tail (Or.inr ⟨x, hxa, hxb⟩))
    have hSB : SB ⊆ (closure SA)ᶜ := fun x hxB hxclA => by
      rw [hclA] at hxclA
      rcases mem_iUnion₂.1 hxB with ⟨b, hb, hxb⟩; rcases mem_iUnion₂.1 hxclA with ⟨a, ha, hxa⟩
      exact hb (ha.tail (Or.inl ⟨x, hxa, hxb⟩))
    have hcov : (⋃ k, C k) ⊆ (closure SB)ᶜ ∪ (closure SA)ᶜ := fun x hx => by
      rcases mem_iUnion.1 hx with ⟨k, hxk⟩
      exact if hk : ReflTransGen adj i k then Or.inl (hSA (mem_biUnion hk hxk))
        else Or.inr (hSB (mem_biUnion hk hxk))
    obtain ⟨xi, hxi⟩ := (hC i).nonempty; obtain ⟨xj, hxj⟩ := (hC j).nonempty
    rcases hconn.2 _ _ isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl hcov
      ⟨xi, mem_iUnion.2 ⟨i, hxi⟩, hSA (mem_biUnion ReflTransGen.refl hxi)⟩
      ⟨xj, mem_iUnion.2 ⟨j, hxj⟩, hSB (mem_biUnion hnot hxj)⟩ with ⟨x, hxS, hxU, hxV⟩
    rcases mem_iUnion.1 hxS with ⟨k, hxk⟩
    exact if hk : ReflTransGen adj i k then hxV (subset_closure (mem_biUnion hk hxk))
      else hxU (subset_closure (mem_biUnion hk hxk))
  · intro hgraph
    refine ⟨by obtain ⟨i⟩ := ‹Nonempty ι›; obtain ⟨x, hx⟩ := (hC i).nonempty; exact ⟨x, mem_iUnion.2 ⟨i, hx⟩⟩, ?_⟩
    intro U V hU hV hcov ⟨x, hxS, hxU⟩ ⟨y, hyS, hyV⟩; by_contra hdisj
    have hsub k (hkU : (C k ∩ U).Nonempty) : C k ⊆ U := fun z hzk =>
      (hcov (mem_iUnion.2 ⟨k, hzk⟩)).resolve_right fun hzV => by
        obtain ⟨w, hwk, hwUV⟩ := (hC k).2 U V hU hV ((subset_iUnion C k).trans hcov) hkU ⟨z, hzk, hzV⟩
        exact hdisj ⟨w, mem_iUnion.2 ⟨k, hwk⟩, hwUV⟩
    have hreach : ∀ a b, ReflTransGen adj a b → (C a ∩ U).Nonempty → (C b ∩ U).Nonempty := by
      intro a b hrt; induction hrt with
      | refl => exact id
      | @tail b c _ hab ih =>
        intro haU; by_contra hcU
        have hbU := hsub b (ih haU)
        have hcV : C c ⊆ V := fun z hzc => (hcov (mem_iUnion.2 ⟨c, hzc⟩)).resolve_left fun hzU => hcU ⟨z, hzc, hzU⟩
        rcases hab with ⟨z, hzcl, hzc⟩ | ⟨z, hzb, hzcl⟩
        · obtain ⟨w, hwV, hwb⟩ := mem_closure_iff.1 hzcl V hV (hcV hzc)
          exact hdisj ⟨w, mem_iUnion.2 ⟨b, hwb⟩, hbU hwb, hwV⟩
        · obtain ⟨w, hwU, hwc⟩ := mem_closure_iff.1 hzcl U hU (hbU hzb)
          exact hcU ⟨w, hwc, hwU⟩
    rcases mem_iUnion.1 hxS with ⟨i, hxi⟩; rcases mem_iUnion.1 hyS with ⟨j, hyj⟩
    obtain ⟨w, hwj, hwUV⟩ := (hC j).2 U V hU hV ((subset_iUnion C j).trans hcov)
      (hreach i j (hgraph i j) ⟨x, hxi, hxU⟩) ⟨y, hyj, hyV⟩
    exact hdisj ⟨w, mem_iUnion.2 ⟨j, hwj⟩, hwUV⟩
