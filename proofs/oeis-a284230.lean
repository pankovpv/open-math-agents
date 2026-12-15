import OMAStatements.S_oeis_a284230

open OMA.S_oeis_a284230 SimpleGraph

private def b : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | k + 2 => (k + 2 + (k + 2) % 2) * b (k + 1) + (k + 1) * b k

private lemma segCard (k : ℕ) (x z : Fin (k + 1)) : Nat.card (Segment k x z) = 1 := by
  let e (i : Fin k) : (pathGraph (k + 1)).edgeSet := ⟨s(i.castSucc, i.succ), pathGraph_adj.mpr (Or.inl rfl)⟩
  have bij : Function.Bijective e := ⟨fun i j h => by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨a, _⟩ | ⟨a, b⟩
      · exact Fin.castSucc_injective _ a
      · have := congrArg Fin.val a; have := congrArg Fin.val b; simp at *; omega,
    fun ⟨s, hs⟩ => Sym2.inductionOn s (fun u v h => by
      rcases pathGraph_adj.mp h with h | h
      · exact ⟨⟨u.1, by have := v.2; change u.1 + 1 = v.1 at h; omega⟩,
          Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨rfl, Fin.ext h⟩))⟩
      · exact ⟨⟨v.1, by have := u.2; change v.1 + 1 = u.1 at h; omega⟩,
          Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨rfl, Fin.ext h⟩))⟩) hs⟩
  have ht : (pathGraph (k + 1)).IsTree :=
    isTree_iff_connected_and_card.mpr ⟨pathGraph_connected k, by rw [← Nat.card_congr (Equiv.ofBijective e bij)]; simp⟩
  obtain ⟨p, hp, _⟩ := ht.existsUnique_path x z
  exact Nat.card_eq_one_iff_unique.mpr ⟨ht.isAcyclic.subsingleton_path x z, ⟨p, hp⟩⟩

private lemma cardAx (k : ℕ) : Nat.card (Axial k) = (k + 1) + (k + 1) % 2 := by
  let e1 : {x : Fin (k + 1) // x.1 ≤ k - x.1} ≃ Fin (k / 2 + 1) :=
    ⟨fun x => ⟨x.1.1, by have := x.2; have := x.1.2; omega⟩,
      fun i => ⟨⟨i.1, by have := i.2; omega⟩, by have := i.2; dsimp; omega⟩, fun _ => rfl, fun _ => rfl⟩
  let e2 : {x : Fin (k + 1) // k - x.1 ≤ x.1} ≃ Fin (k / 2 + 1) :=
    ⟨fun x => ⟨k - x.1.1, by have := x.2; have := x.1.2; omega⟩,
      fun i => ⟨⟨k - i.1, by omega⟩, by have := i.2; dsimp; omega⟩,
      fun x => Subtype.ext (Fin.ext (by have := x.1.2; dsimp; omega)),
      fun i => Fin.ext (by have := i.2; dsimp; omega)⟩
  change Nat.card (_ ⊕ _) = _
  rw [Nat.card_congr (Equiv.sumCongr e1 e2), Nat.card_sum, Nat.card_fin]; omega

private lemma walkCard : ∀ k (z : Fin (k + 1)), Finite (WalkTo k z) ∧ Nat.card (WalkTo k z) = b k := by
  let _ (k : ℕ) (x z : Fin (k + 1)) : Finite (Segment k x z) :=
    Nat.finite_of_card_ne_zero (by rw [segCard]; decide)
  let _ (k : ℕ) : Fintype (Axial k) := by unfold Axial; infer_instance
  intro k
  induction k using Nat.twoStepInduction with
  | zero => intro z; exact ⟨by change Finite (Segment 0 0 z); infer_instance, segCard 0 0 z⟩
  | one =>
    intro z
    exact ⟨by simp only [WalkTo]; infer_instance, by
      simp only [WalkTo, Nat.card_sigma, Nat.card_prod, segCard, mul_one,
        Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, cardAx]; rfl⟩
  | more k h0 h1 =>
    intro z
    let _ x := (h0 x).1; let _ x := (h1 x).1
    refine ⟨by rw [WalkTo]; infer_instance, ?_⟩
    rw [WalkTo, Nat.card_sum]
    simp only [Nat.card_sigma, Nat.card_prod, segCard, mul_one, (h0 _).2, (h1 _).2,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, cardAx, Nat.card_fin, b]

theorem OMA.solution : type_of% @OMA.S_oeis_a284230.main := by
  intro n hn
  simp only [a, (walkCard _ _).2]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have bs j : (b (j + 2) : ℤ) = ((j : ℤ) + 2 + ((j + 2) % 2 : ℕ)) * b (j + 1) + ((j : ℤ) + 1) * b j := by
    exact_mod_cast (show b (j + 2) = _ from rfl)
  change (b (k + 4) : ℤ) - b (k + 3) + (-((k : ℤ) + 4) ^ 2 - ((k : ℤ) + 4) + 3) * b (k + 2) +
    (-((k : ℤ) + 4) + 2) * b (k + 1) + (((k : ℤ) + 4) - 2) * (((k : ℤ) + 4) - 3) * b k = 0
  have h2 : (k + 2) % 2 = k % 2 := by omega
  have h3 : (k + 1 + 2) % 2 = 1 - k % 2 := by omega
  have h4 : (k + 2 + 2) % 2 = k % 2 := by omega
  rw [bs (k + 2), bs (k + 1), bs k]
  rcases Nat.mod_two_eq_zero_or_one k with hp | hp <;>
    simp only [h2, h3, h4, hp, Nat.reduceSub, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] <;> ring
