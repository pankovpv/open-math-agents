import OMAStatements.S_oeis_a384318
import Mathlib

open Finset OMA.S_oeis_a384318

theorem OMA.solution : type_of% @OMA.S_oeis_a384318.main := fun n => by
  classical
  unfold a; congr 1; refine filter_congr fun y hy => ?_
  have hpos : ∀ t ∈ y, 0 < t := fun t ht => by
    simp only [strictPartitions, mem_filter, mem_powerset] at hy
    have := mem_Icc.mp (hy.1 ht); omega
  have ofFam {f : ℕ → Finset ℕ} (hf : IsFamily y f) (hne : ∃ s ∈ y, f s ≠ {s}) : NotMaximallyRefined y := by
    obtain ⟨hf1, hf2⟩ := hf
    obtain ⟨s, hsm, hmin⟩ := exists_min_image _ id (let ⟨s, hs, h⟩ := hne; ⟨s, mem_filter.mpr ⟨hs, h⟩⟩)
    obtain ⟨hs, hfs⟩ := mem_filter.mp hsm
    refine ⟨s, hs, f s, fun t ht => ⟨(hf1 s hs).1 t ht, fun hty => ?_⟩, (hf1 s hs).2⟩
    by_cases hts : t = s
    · subst hts
      have h := add_sum_erase (f t) id ht; rw [(hf1 t hs).2] at h
      have h0 : ((f t).erase t).sum id = 0 := by simp only [id] at h ⊢; omega
      have he : (f t).erase t = ∅ := eq_empty_iff_forall_notMem.2 fun x hx =>
        ((hf1 t hs).1 x (mem_of_mem_erase hx)).ne' ((sum_eq_zero_iff.1 h0) x hx)
      exact hfs (by simpa [he] using (insert_erase ht).symm)
    · have hle : t ≤ s := (hf1 s hs).2 ▸ single_le_sum (f := id) (fun _ _ => Nat.zero_le _) ht
      have hft : f t = {t} := by
        by_contra hc; have := hmin t (mem_filter.mpr ⟨hty, hc⟩); simp only [id] at this; omega
      exact (disjoint_singleton_right.mp (hft ▸ hf2 s hs t hty (Ne.symm hts))) ht
  refine ⟨fun ⟨s, hs, T, hT, hTs⟩ => ?_, fun ⟨f, g, hf, hg, s, hs, hfg⟩ => ?_⟩
  · let fam (t : ℕ) := if t = s then T else {t}
    refine ⟨fam, fun t => {t}, ⟨fun t ht => ?_, fun t ht u hu htu => ?_⟩, ⟨fun t ht => by simpa using hpos t ht, fun t _ u _ htu => by simpa using htu⟩, s, hs, ?_⟩
    · by_cases h : t = s
      · subst h; simp only [fam, if_true]; exact ⟨fun x hx => (hT x hx).1, hTs⟩
      · simp only [fam, h, if_false, mem_singleton, forall_eq, sum_singleton, id]; exact ⟨hpos t ht, trivial⟩
    · by_cases h1 : t = s
      · subst h1; simp only [fam, if_true, Ne.symm htu, if_false, disjoint_singleton_right]; exact fun hm => (hT u hm).2 hu
      · by_cases h2 : u = s
        · subst h2; simp only [fam, if_true, h1, if_false, disjoint_singleton_left]; exact fun hm => (hT t hm).2 ht
        · simp only [fam, h1, h2, if_false, disjoint_singleton]; exact htu
    · simp only [fam, if_true]; exact fun he => (hT s (he ▸ mem_singleton_self s)).2 hs
  · by_cases h1 : f s = {s}
    · exact ofFam hg ⟨s, hs, fun e => hfg (h1.trans e.symm)⟩
    · exact ofFam hf ⟨s, hs, h1⟩
