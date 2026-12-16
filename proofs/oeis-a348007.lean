import OMAStatements.S_oeis_a348007

open OMA.S_oeis_a348007

theorem OMA.solution : type_of% @OMA.S_oeis_a348007.main := by
  classical
  intro collatz n hn h2 h4 h8
  have reaches := collatz n (by omega)
  have hit : orbit n (firstHit n) = 1 := by rw [firstHit, dif_pos reaches]; exact Nat.find_spec reaches
  have osucc (m i : ℕ) : orbit m (i + 1) = step (orbit m i) := Function.iterate_succ_apply' step i m
  let InTail (x : ℕ) : Prop := x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 8
  have enters : ∃ j, InTail (orbit n j) := ⟨firstHit n, Or.inl hit⟩
  have hfirst : InTail (orbit n (Nat.find enters)) := Nat.find_spec enters
  have hle : Nat.find enters ≤ firstHit n := Nat.find_min' enters (Or.inl hit)
  have hpos : 0 < Nat.find enters := by
    by_contra! h; rw [Nat.eq_zero_of_le_zero h] at hfirst; simp only [InTail, orbit, Function.iterate_zero, id_eq] at hfirst; omega
  let i := Nat.find enters - 1
  have hout : ¬ InTail (orbit n i) := Nat.find_min enters (by omega)
  have h16 : orbit n i = 16 := by
    have hin : InTail (step (orbit n i)) := by rw [← osucc, show i + 1 = Nat.find enters by dsimp [i]; omega]; exact hfirst
    dsimp only [InTail] at hout hin; unfold step at hin; split at hin <;> omega
  have shift (j : ℕ) : orbit n (i + j) = orbit 16 j := by
    rw [show orbit n (i + j) = step^[j] (orbit n i) by rw [Nat.add_comm]; exact Function.iterate_add_apply step j i n, h16]; rfl
  have fits : i + 4 ≤ firstHit n := by
    by_contra! h
    have hshort := shift (firstHit n - i)
    rw [show i + (firstHit n - i) = firstHit n by omega, hit] at hshort
    exact (by decide : ∀ j : Fin 4, orbit 16 j.1 ≠ 1) ⟨firstHit n - i, by omega⟩ hshort.symm
  have hfour : HalvingRun n (firstHit n) i 4 := ⟨by decide, fits, fun j hj => by rw [shift]; exact (by decide : ∀ j : Fin 4, orbit 16 j.1 % 2 = 0) ⟨j, hj⟩⟩
  have mruns {t k j : ℕ} : (j, k) ∈ runs n t ↔ HalvingRun n t j k := by
    rw [runs, Finset.mem_filter]
    exact ⟨And.right, fun hr => ⟨Finset.mk_mem_product (Finset.mem_range.mpr (by have := hr.1; have := hr.2.1; omega))
      (Finset.mem_range.mpr (by have := hr.1; have := hr.2.1; omega)), hr⟩⟩
  have hi : (i, 4) ∈ runs n (firstHit n) := mruns.mpr hfour
  have hlen : 4 ≤ longest n (firstHit n) := Finset.le_sup (f := Prod.snd) hi
  obtain ⟨p, hp, hpl⟩ := Finset.exists_mem_eq_sup _ ⟨(i, 4), hi⟩ Prod.snd
  obtain ⟨⟨j, k⟩, hj, hbest⟩ := Finset.exists_mem_eq_sup _ (⟨p, Finset.mem_filter.mpr ⟨hp, hpl.symm⟩⟩ : ((runs n (firstHit n)).filter (fun q => q.2 = longest n (firstHit n))).Nonempty) (fun p => orbit n p.1)
  obtain ⟨hmem, hk⟩ := Finset.mem_filter.mp hj
  have hrun : HalvingRun n (firstHit n) j (longest n (firstHit n)) := hk ▸ mruns.mp hmem
  refine ⟨?_, ⟨i, hfour⟩⟩
  rw [a, if_pos reaches, bestStart, hbest]
  have tw (m : ℕ) (hm : m < 4) : orbit n (j + m) = 2 * orbit n (j + (m + 1)) := by
    have he := hrun.2.2 m (by omega); rw [← Nat.add_assoc, osucc, step, if_pos he]; omega
  have h0 : orbit n j = 2 * orbit n (j + 1) := tw 0 (by decide)
  have h1 : orbit n (j + 1) = 2 * orbit n (j + 2) := tw 1 (by decide)
  have h2 : orbit n (j + 2) = 2 * orbit n (j + 3) := tw 2 (by decide)
  have h3 : orbit n (j + 3) = 2 * orbit n (j + 4) := tw 3 (by decide)
  dsimp only at *; omega
