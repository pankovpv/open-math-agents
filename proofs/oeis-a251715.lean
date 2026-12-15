import OMAStatements.S_oeis_a251715

open OMA.S_oeis_a251715

theorem OMA.solution : type_of% @OMA.S_oeis_a251715.main := by
  classical
  have hq1 l p t o (hl : 0 < l) (hp : 1 < p) (hc : Nat.Coprime l p) :
      eligible (l :: p :: t :: o) l p (next (l :: p :: t :: o)) := by
    have h0 : ∃ m, eligible (l :: p :: t :: o) l p m := by
      let ts := l :: p :: t :: o
      have hsum {x} (hx : x ∈ ts) : x ≤ ts.sum := List.single_le_sum (fun _ _ => Nat.zero_le _) x hx
      obtain ⟨q, hqb, hqp⟩ := Nat.exists_infinite_primes (ts.sum + 4)
      have hl_b : l ≤ ts.sum := hsum List.mem_cons_self
      have hqc : Nat.Coprime q l := hqp.coprime_iff_not_dvd.2 fun hd => by have := Nat.le_of_dvd hl hd; omega
      have hlg : q ≤ p * q := Nat.le_mul_of_pos_left _ (by omega)
      refine ⟨p * q, by omega, fun hm => by have := hsum hm; omega, Nat.coprime_mul_iff_left.2 ⟨hc.symm, hqc⟩,
        lt_of_lt_of_le hp (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) (Nat.dvd_gcd ⟨q, rfl⟩ dvd_rfl))⟩
    simpa only [next, dif_pos h0] using Nat.find_spec h0
  have hq2 n : ∃ l p t o, history (n + 3) = l :: p :: t :: o ∧ 1 < l ∧ 1 < p ∧ Nat.Coprime l p := by
    induction n with
    | zero => exact ⟨3, 2, 1, [], rfl, by decide, by decide, by decide⟩
    | succ n ih =>
      obtain ⟨l, p, t, o, h, hl, hp, hc⟩ := ih
      have hs := hq1 l p t o (by omega) hp hc
      exact ⟨next (l :: p :: t :: o), l, p, t :: o, by change history (n + 3 + 1) = _; rw [history, h],
        lt_of_lt_of_le (by decide) hs.1, hl, hs.2.2.1⟩
  have hq3 n : 0 < next (history n) ∧ next (history n) ∉ history n := by
    rcases n with _ | _ | _ | n
    · change 0 < 1 ∧ 1 ∉ ([] : List ℕ); decide
    · change 0 < 2 ∧ 2 ∉ ([1] : List ℕ); decide
    · change 0 < 3 ∧ 3 ∉ ([2, 1] : List ℕ); decide
    · obtain ⟨l, p, t, o, h, hl, hp, hc⟩ := hq2 n
      rw [h]; have hs := hq1 l p t o (by omega) hp hc
      exact ⟨lt_of_lt_of_le (by decide) hs.1, hs.2.1⟩
  have hq5 {i n} (hi : 0 < i) (hin : i ≤ n) : yellowstone i ∈ history n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases he : i = n + 1
      · subst i; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih (by omega))
  have hq6 {i j} (hi : 0 < i) (hij : i < j) : yellowstone i ≠ yellowstone j := by
    cases j with
    | zero => omega
    | succ n => intro he; change yellowstone i = next (history n) at he; exact (hq3 n).2 (he ▸ hq5 hi (by omega))
  have hq8 n : (prime n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  have hq9 {n i} (hi : i ∈ rowIndices n) : prime n * rowValue n i = yellowstone i := Nat.mul_div_cancel' hi.2
  refine ⟨fun h n _ => ?_, fun h => ?_⟩
  · have hp := (hq8 n).pos
    refine ⟨fun i hi => Nat.div_pos (Nat.le_of_dvd (h.1 hi.1) hi.2) hp,
      fun i hi j hj he => h.2.1 hi.1 hj.1 (by rw [← hq9 hi, ← hq9 hj, he]),
      fun m hm => let ⟨i, hi, hv⟩ := h.2.2 (Nat.mul_pos hp hm);
        ⟨i, ⟨hi, ⟨m, hv⟩⟩, (congrArg (· / prime n) hv).trans (Nat.mul_div_cancel_left m hp)⟩⟩
  · refine ⟨fun i hi => by cases i with | zero => exact (lt_irrefl 0 hi).elim | succ n => exact (hq3 n).1,
      fun i hi j hj he => (lt_trichotomy i j).elim (fun h => (hq6 hi h he).elim) (·.elim id fun h => (hq6 hj h he.symm).elim),
      fun m hm => ?_⟩
    by_cases h1 : m = 1
    · exact h1 ▸ ⟨1, Nat.zero_lt_one, rfl⟩
    · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨k, _, hk⟩ := Nat.exists_lt_card_nth_eq (p := Nat.Prime) hp
      obtain ⟨i, hi, hv⟩ := (h (k + 1) (Nat.succ_pos k)).2.2 (Nat.div_pos (Nat.le_of_dvd hm hd) hp.pos)
      exact ⟨i, hi.1, by rw [← hq9 hi, hv, show prime (k + 1) = p by simpa [prime] using hk, Nat.mul_div_cancel' hd]⟩
