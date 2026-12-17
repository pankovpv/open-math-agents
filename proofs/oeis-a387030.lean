import OMAStatements.S_oeis_a387030

open OMA.S_oeis_a387030

private def isG (p : ℕ × ℕ) : Bool := decide (2 * p.1 < p.2)

private lemma sll (xs : List ℕ) (d : ℕ) (cur : List ℕ) (cmp : List (List ℕ)) :
    (List.splitBy.loop (fun d e : ℕ => decide (e ≤ 2 * d)) xs d cur cmp).length =
      cmp.length + 1 + ((d :: xs).zip xs).countP isG := by
  induction xs generalizing d cur cmp with
  | nil => simp [List.splitBy.loop]
  | cons e xs ih =>
    by_cases h : e ≤ 2 * d
    · simp [List.splitBy.loop, h, ih, isG, Nat.not_lt.mpr h]
    · simp only [List.splitBy.loop, h, decide_false, List.zip_cons_cons, List.countP_cons,
        isG, show 2 * d < e by omega, decide_true, if_true]
      rw [ih]; simp only [List.length_cons]; omega

private lemma nb {l : List ℕ} (hs : l.Pairwise (· ≤ ·)) {d e z : ℕ}
    (hp : (d, e) ∈ l.zip l.tail) (hz : z ∈ l) (hdz : d < z) (hze : z < e) : False := by
  induction l generalizing d e z with
  | nil => simp at hp
  | cons a l ih =>
    cases l with
    | nil => simp at hp
    | cons b rest =>
      rw [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
      have ⟨ha, hsT⟩ := List.pairwise_cons.mp hs
      rcases hp with hp | hp
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        rcases List.mem_cons.mp hz with rfl | hz
        · exact lt_irrefl _ hdz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact lt_irrefl _ hze
        exact not_lt_of_ge ((List.pairwise_cons.mp hsT).1 _ hz) hze
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact not_lt_of_ge (ha _ (List.of_mem_zip hp).1) hdz
        exact ih hsT hp hz hdz hze

theorem OMA.solution : type_of% @OMA.S_oeis_a387030.main := fun n hn => by
  have h1 : 1 ∈ sortedDivisors n := by simpa only [sortedDivisors, Finset.mem_sort] using Nat.one_mem_divisors.mpr (by omega)
  have hC : ((sortedDivisors n).zip (sortedDivisors n).tail).countP isG =
      ((sortedDivisors n).zip (sortedDivisors n).tail).countP (fun p => decide (Odd p.2 ∧ 2 * p.1 ≤ p.2)) := by
    refine List.countP_congr fun ⟨d, e⟩ hp => ?_
    suffices 2 * d < e ↔ Odd e ∧ 2 * d ≤ e by simpa [isG] using this
    refine ⟨fun h => ⟨Nat.not_even_iff_odd.mp fun ⟨hf, hhf⟩ => ?_, h.le⟩, fun ⟨⟨k, hk⟩, h⟩ => by omega⟩
    have heD := Nat.mem_divisors.mp (by simpa only [sortedDivisors, Finset.mem_sort] using List.tail_subset _ (List.of_mem_zip hp).2)
    have hhd : hf ∣ e := ⟨2, by omega⟩
    have hhm : hf ∈ sortedDivisors n := by
      simpa only [sortedDivisors, Finset.mem_sort] using Nat.mem_divisors.mpr ⟨hhd.trans heD.1, heD.2⟩
    exact nb (Finset.pairwise_sort n.divisors (· ≤ ·)) hp hhm (by omega) (by omega)
  simp only [row, a237271, List.length_map, ← hC]
  cases hd : sortedDivisors n with
  | nil => simp [hd] at h1
  | cons d ds => simp only [List.splitBy, List.tail_cons, sll, List.length_nil, Nat.zero_add]
