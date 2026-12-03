import OMAStatements.S_mo_123067

open Set

theorem OMA.solution : type_of% @OMA.S_mo_123067.main := by
  intro X _ s
  let P : Set X → Prop := fun A =>
    (∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ A = ⋃ i, u i) ∨
    (∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ Aᶜ = ⋃ i, u i)
  have hP_empty : P ∅ := by
    left
    refine ⟨fun _ => ∅, fun _ => Bornology.isBounded_empty, ?_⟩
    simp
  have hP_compl : ∀ A, P A → P Aᶜ := by
    intro A hA
    rcases hA with h1 | h2
    · right; simpa using h1
    · left; exact h2
  have hP_iUnion : ∀ f : ℕ → Set X, (∀ n, P (f n)) → P (⋃ n, f n) := by
    intro f hf
    by_cases hall : ∀ n, ∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ f n = ⋃ i, u i
    · left
      choose u hu_bdd hu_eq using hall
      let e := Nat.pairEquiv
      refine ⟨fun k => u (e.symm k).1 (e.symm k).2, fun k => hu_bdd _ _, ?_⟩
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨n, hxn⟩
        rw [hu_eq n, mem_iUnion] at hxn
        rcases hxn with ⟨i, hxi⟩
        refine ⟨e (n, i), ?_⟩
        simpa using hxi
      · rintro ⟨k, hxk⟩
        refine ⟨(e.symm k).1, ?_⟩
        rw [hu_eq (e.symm k).1, mem_iUnion]
        exact ⟨(e.symm k).2, hxk⟩
    · right
      have hex : ∃ n0, ¬ (∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ f n0 = ⋃ i, u i) := by
        by_contra h
        apply hall
        intro n
        by_contra hn
        exact h ⟨n, hn⟩
      rcases hex with ⟨n0, hn0⟩
      have hcomp : ∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ (f n0)ᶜ = ⋃ i, u i :=
        (hf n0).resolve_left hn0
      rcases hcomp with ⟨u, hu_bdd, hu_eq⟩
      refine ⟨fun i => u i ∩ (⋃ n, f n)ᶜ, fun i => (hu_bdd i).subset inter_subset_left, ?_⟩
      ext x
      simp only [mem_iUnion, mem_inter_iff]
      constructor
      · intro hx
        have hxn0 : x ∈ (f n0)ᶜ := by
          intro h
          exact hx (mem_iUnion.mpr ⟨n0, h⟩)
        rw [hu_eq, mem_iUnion] at hxn0
        rcases hxn0 with ⟨i, hxi⟩
        exact ⟨i, hxi, hx⟩
      · rintro ⟨i, _, hx⟩
        exact hx
  let M : MeasurableSpace X :=
    { MeasurableSet' := P
      measurableSet_empty := hP_empty
      measurableSet_compl := hP_compl
      measurableSet_iUnion := hP_iUnion }
  constructor
  · intro hs
    have hle : MeasurableSpace.generateFrom {t : Set X | Bornology.IsBounded t} ≤ M := by
      rw [MeasurableSpace.generateFrom_le_iff]
      intro t ht
      change P t
      left
      refine ⟨fun _ => t, fun _ => ht, ?_⟩
      exact (Set.iUnion_const t).symm
    exact hle s hs
  · intro hs
    letI : MeasurableSpace X := MeasurableSpace.generateFrom {t : Set X | Bornology.IsBounded t}
    have hbdd_meas : ∀ t : Set X, Bornology.IsBounded t → MeasurableSet t :=
      fun t ht => MeasurableSpace.measurableSet_generateFrom ht
    rcases hs with ⟨u, hu_bdd, rfl⟩ | ⟨u, hu_bdd, hc⟩
    · exact MeasurableSet.iUnion fun i => hbdd_meas (u i) (hu_bdd i)
    · have hcm : MeasurableSet sᶜ := by
        rw [hc]
        exact MeasurableSet.iUnion fun i => hbdd_meas (u i) (hu_bdd i)
      simpa using hcm.compl
