import OMAStatements.S_mo_71789

open CategoryTheory Limits Filter

theorem OMA.solution : type_of% @OMA.S_mo_71789.main := by
  intro T hT hall
  let Z : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ
  let P : AddCommGrpCat.{0} := AddCommGrpCat.of PUnit
  have hZP : Z ≠ P := by
    intro h
    have hcard : Nat.card Z = Nat.card P := congr_arg (fun A : AddCommGrpCat.{0} => Nat.card A) h
    have hZ : Nat.card Z = 0 := Nat.card_eq_zero_of_infinite
    have hP : Nat.card P = 1 := by simp [P]
    omega
  -- Functor F : ℕ ⥤ AddCommGrpCat with constant object Z and zero morphisms for n < m
  let F : ℕ ⥤ AddCommGrpCat.{0} :=
    { obj := fun _ => Z
      map := fun {m n} h => if m = n then 𝟙 Z else 0
      map_id := fun _ => by simp
      map_comp := fun {k m n} h1 h2 => by
        have hk : k ≤ m := leOfHom h1
        have hm : m ≤ n := leOfHom h2
        by_cases hkm : k = m
        · subst hkm
          by_cases hmn : k = n <;> simp [hmn]
        · have hkn : k ≠ n := by omega
          simp [hkm, hkn] }
  let c : Cocone F :=
    { pt := P
      ι :=
        { app := fun _ => 0
          naturality := fun {m n} f => by simp } }
  have hc : IsColimit c :=
    { desc := fun _ => 0
      fac := fun s n => by
        have hstep : F.map (homOfLE (Nat.le_succ n)) ≫ s.ι.app (n + 1) = s.ι.app n :=
          s.ι.naturality (homOfLE (Nat.le_succ n))
        have hmap0 : F.map (homOfLE (Nat.le_succ n)) = 0 := by
          change (if n = n + 1 then 𝟙 Z else 0) = 0
          simp
        rw [hmap0, Limits.zero_comp] at hstep
        simp [c, hstep.symm]
      uniq := fun s m _ => by
        ext x
        cases x
        change m.hom 0 = (0 : AddCommGrpCat.of PUnit ⟶ s.pt).hom 0
        simp }
  letI : TopologicalSpace AddCommGrpCat.{0} := T
  have htend : Tendsto (fun _ : ℕ => Z) atTop (nhds P) := hall F c hc
  exact hZP (tendsto_const_nhds_iff.mp htend)
