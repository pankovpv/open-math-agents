import OMAStatements.S_oeis_a113593
open OMA.S_oeis_a113593

private def sd (n : ℕ) : ℕ := [0, 0, 1, 2, 6, 6, 30, 150].getD n 0
private def st (n : ℕ) : ℕ := [0, 2, 2, 3, 5, 5, 7, 7].getD n 0
private def pr (n : ℕ) : ℕ := if n < 8 then sd n else primorial n

set_option maxHeartbeats 6000000 in
private lemma smin (n : Fin 8) (hn : 0 < n.val) : IsLeast (differences n.val) (sd n.val) := by
  have w : ∀ t : Fin 8, 0 < t.val → (1 < t.val → 0 < sd t.val) ∧ ∀ j : Fin t.val, (st t.val + j.val * sd t.val).Prime := by decide +kernel
  refine ⟨⟨(w n hn).1, st n.val, (w n hn).2⟩, fun d ⟨hd, a, ha⟩ => ?_⟩
  by_contra! hlt
  let e : Fin (sd n.val) := ⟨d, hlt⟩
  by_cases hsm : a < 8
  · exact (by decide +kernel : ∀ t : Fin 8, ∀ f : Fin (sd t.val), (1 < t.val → 0 < f.val) →
      ∀ b : Fin 8, ¬ ∀ j : Fin t.val, (b.val + j.val * f.val).Prime) n e hd ⟨a, hsm⟩ ha
  · refine (by decide +kernel : ∀ t : Fin 8, ∀ f : Fin (sd t.val), (1 < t.val → 0 < f.val) →
      ¬ ∀ q : Fin 8, q.val.Prime → q.val ≤ t.val → q.val ∣ f.val) n e hd fun q hq hqn => ?_
    change q.val ∣ d; by_contra hnd
    obtain ⟨j, hj⟩ := (by decide +kernel : ∀ p : Fin 8, p.val.Prime → ∀ u v : Fin p.val, v.val ≠ 0 →
      ∃ j : Fin p.val, (u.val + j.val * v.val) % p.val = 0) q hq
      ⟨a % q.val, Nat.mod_lt _ hq.pos⟩ ⟨d % q.val, Nat.mod_lt _ hq.pos⟩ fun hz => hnd (Nat.dvd_of_mod_eq_zero hz)
    have hdvd : q.val ∣ a + j.val * d := Nat.dvd_of_mod_eq_zero
      (Eq.trans (Eq.symm ((Nat.mod_modEq a q.val).add ((Nat.mod_modEq d q.val).mul_left j.val))) hj)
    have eq : q.val = a + j.val * d := (Nat.dvd_prime_two_le (ha ⟨j.val, lt_of_lt_of_le j.isLt hqn⟩) hq.two_le).mp hdvd
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a113593.main := fun hw d => by
  have am (n : ℕ) (hn : 0 < n) : IsLeast (differences n) (pr n) := by
    by_cases h : n < 8
    · simpa [pr, h] using smin ⟨n, h⟩ hn
    · simpa [pr, h] using hw n (by omega)
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hn, hd⟩
    rw [hd.unique (am n hn)]
    by_cases h : n < 8
    · rw [pr, if_pos h]
      rcases (by decide +kernel : ∀ t : Fin 8, sd t.val = 0 ∨ sd t.val = 150 ∨
        ∃ k : Fin 8, sd t.val = primorial k.val) ⟨n, h⟩ with h0 | h150 | ⟨k, hk⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl h150)
      · exact Or.inr (Or.inr ⟨k.val, hk⟩)
    · exact Or.inr (Or.inr ⟨n, if_neg h⟩)
  · rintro (rfl | rfl | ⟨k, rfl⟩)
    · exact ⟨1, by decide, am 1 (by decide)⟩
    · exact ⟨7, by decide, am 7 (by decide)⟩
    · by_cases h : k < 8
      · obtain ⟨i, hi, he⟩ := (by decide +kernel : ∀ t : Fin 8, ∃ i : Fin 9, 0 < i.val ∧ pr i.val = primorial t.val) ⟨k, h⟩
        exact ⟨i.val, hi, he ▸ am i.val hi⟩
      · exact ⟨k, by omega, hw k (by omega)⟩
