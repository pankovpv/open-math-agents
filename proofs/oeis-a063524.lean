import OMAStatements.S_oeis_a063524
import Mathlib

-- Credit: @Squee451.

open OMA.S_oeis_a063524 SimpleGraph

theorem OMA.solution : type_of% @OMA.S_oeis_a063524.main := by
  classical
  intro n hn
  split_ifs with h
  · subst n
    have deg1 (v : Node 1) : ((lattice 1).neighborSet v).ncard = 2 := by
      refine Set.ncard_eq_two.mpr ⟨(v.1, v.2.rev), (v.1.rev, v.2), ?_, ?_⟩
      · rcases v with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> decide
      · ext ⟨k, l⟩; rcases v with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [lattice, neighborSet, Fin.rev]
    have conn1 : (lattice 1).Connected := (connected_iff_exists_forall_reachable _).mpr ⟨(0, 0), fun ⟨i, j⟩ =>
      Reachable.trans (v := ((0, j) : Node 1))
        (by fin_cases j <;> first | exact .refl _ | exact Adj.reachable (by simp [lattice]))
        (by fin_cases i <;> first | exact .refl _ | exact Adj.reachable (by simp [lattice]))⟩
    refine Set.ncard_eq_one.mpr ⟨lattice 1, Set.ext fun G => ?_⟩
    change (IsHamiltonianCircuit G ∧ IsD4Invariant G) ↔ G = lattice 1
    refine ⟨fun ⟨c, _⟩ => by
      ext u v
      exact Set.ext_iff.mp (Set.eq_of_subset_of_ncard_le (fun _ h => c.1 h)
        (by rw [deg1, c.2.2]) : G.neighborSet u = (lattice 1).neighborSet u) v, ?_⟩
    rintro rfl
    refine ⟨⟨le_rfl, conn1, deg1⟩, fun ⟨i, j⟩ ⟨k, l⟩ => ?_⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [lattice, rot, diag, Fin.rev]
  · rw [Set.ncard_eq_zero]
    refine Set.eq_empty_iff_forall_notMem.mpr fun G ⟨c, t⟩ => ?_
    let U := {u : Node n // u.1 ≤ u.2}
    let F : SimpleGraph U := G.induce {u : Node n | u.1 ≤ u.2}
    let fold (u : Node n) : U := if h : u.1 ≤ u.2 then ⟨u, h⟩ else ⟨diag u, le_of_not_ge h⟩
    have cross {u v : Node n} (h : (lattice n).Adj u v) (hu : u.1 ≤ u.2) (hv : ¬ v.1 ≤ v.2) : diag u = u := by
      ext <;> simp only [diag, lattice, Fin.ext_iff, Fin.le_def] at * <;> omega
    have hconn : F.Connected := c.2.1.map (f := ⟨fold, fun {u v} h => by
      change G.Adj (fold u).1 (fold v).1
      have ht := (t u v).2.mpr h
      by_cases a : u.1 ≤ u.2 <;> by_cases b : v.1 ≤ v.2 <;> simp [fold, a, b]
      · exact h
      · rwa [cross (c.1 h) a b] at ht
      · rwa [cross (c.1 h.symm) b a] at ht
      · exact ht⟩) fun ⟨u, hu⟩ => ⟨u, show fold u = _ by simp [fold, show u.1 ≤ u.2 from hu]⟩
    have deg (u : U) : F.degree u ≤ 2 := (Copy.induce G {u | u.1 ≤ u.2} |>.degree_le u).trans
      (show G.degree u.1 = 2 by simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using c.2.2 u.1).le
    have ddeg (u : U) (hu : u.1.1 = u.1.2) : F.degree u ≤ 1 := by
      rw [← card_neighborSet_eq_degree]
      refine Fintype.card_le_one_iff_subsingleton.mpr ⟨fun a b => Subtype.ext ?_⟩
      have ha2 : G.Adj u.1 a.1.1 := a.2
      have hb2 : G.Adj u.1 b.1.1 := b.2
      have hd : diag u.1 = u.1 := by ext <;> simp [diag, hu]
      have hm := hd ▸ (t _ _).2.mpr ha2
      have hn : a.1.1.1 ≠ a.1.1.2 := by have := c.1 ha2; simp only [lattice, Fin.ext_iff] at *; omega
      obtain ⟨x, y, _, hxy⟩ := Set.ncard_eq_two.mp (c.2.2 u.1)
      have mem {w} (hw : G.Adj u.1 w) : w = x ∨ w = y := (Set.ext_iff.mp hxy w).mp hw
      have h1 := mem ha2; have h2 := mem hm; have h3 := mem hb2
      have hne : a.1.1 ≠ diag a.1.1 := fun h => hn (congrArg Prod.fst h)
      have hab : a.1.1 = b.1.1 ∨ diag a.1.1 = b.1.1 := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> simp_all
      rcases hab with h | h
      · exact Subtype.ext h
      · have ha := a.1.2; have hb := b.1.2; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        simp only [diag, Fin.ext_iff, Fin.le_def] at *; omega
    let e : {u : U // u.1.1 = u.1.2} ≃ Fin (2 * n) :=
      ⟨fun u => u.1.1.1, fun i => ⟨⟨(i, i), le_rfl⟩, rfl⟩,
        fun u => Subtype.ext (Subtype.ext (Prod.ext rfl u.2)), fun _ => rfl⟩
    have hc : (∑ u : U, if u.1.1 = u.1.2 then 1 else 0) = 2 * n := by
      simpa [Fintype.card_subtype, Finset.sum_boole] using Fintype.card_congr e
    have hs := Finset.sum_le_sum (s := Finset.univ)
      (f := fun u : U => F.degree u + if u.1.1 = u.1.2 then 1 else 0)
      (g := fun _ => 2) (fun u _ => by split <;> grind)
    rw [Finset.sum_add_distrib, hc, F.sum_degrees_eq_twice_card_edges] at hs
    have he := hconn.card_vert_le_card_edgeSet_add_one
    change Nat.card U ≤ Nat.card F.edgeSet + 1 at he
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← F.edgeFinset_card] at he
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hs
    omega
