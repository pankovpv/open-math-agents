import OMAStatements.S_oeis_a028841

-- Original proof by @jleguina.
open OMA.S_oeis_a028841 PowerSeries

private def R (n : ℕ) : Prop := n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 5 ∨ n % 9 = 8
private instance : DecidablePred R := fun n => by unfold R; infer_instance

private lemma idr_p (n : ℕ) : idr n < 10 ∧ idr n % 9 = n % 9 ∧ (0 < n → 0 < idr n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 10
    · rw [idr, dif_pos h]; simp [h]
    · have hlt : ds n < n := by unfold ds; rw [Nat.digits_def' (by decide) (by omega), List.sum_cons]; have := Nat.digit_sum_le 10 (n / 10); omega
      obtain ⟨h1, h2, h3⟩ := ih (ds n) hlt
      rw [idr, dif_neg (by omega)]
      exact ⟨h1, h2.trans (Nat.modEq_nine_digits_sum n).symm, fun hn => h3 <| (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 hn.ne')).trans_le (List.le_sum_of_mem (List.getLast_mem _))⟩

private lemma P_eq : P = R := by
  funext n; apply propext; unfold P R
  by_cases hn : 0 < n
  · obtain ⟨hlt, hmod, hpos⟩ := idr_p n
    have hf (d : ℕ) (hd : 1 ≤ d) (hd9 : d ≤ 9) : (∃ k, Nat.fib k = d) ↔ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 8 := by
      refine ⟨fun ⟨k, hk⟩ => ?_, fun h => by rcases h with rfl | rfl | rfl | rfl | rfl; exacts [⟨1, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩]⟩
      by_cases h7 : k < 7
      · interval_cases k <;> simp [Nat.fib_add_two] at hk <;> omega
      · have : 13 ≤ Nat.fib k := Nat.fib_mono (show 7 ≤ k by omega); omega
    rw [hf _ (hpos hn) (by omega)]; omega
  · omega

private lemma rec_a : ∀ n, 6 < n → (a n : ℤ) = a (n - 1) + a (n - 5) - a (n - 6) := by
  have hper (m : ℕ) : R (m + 9) ↔ R m := by unfold R; omega
  have hinf : (Set.ofPred R).Infinite := Set.infinite_of_not_bddAbove <| not_bddAbove_iff.mpr fun n => ⟨9 * n + 1, Or.inl (by omega), by omega⟩
  have h5 (k : ℕ) : Nat.nth R (k + 5) = Nat.nth R k + 9 := by
    have sc : Nat.count (fun i => R (i + 9)) (Nat.nth R k) = k := by simpa only [Nat.count_eq_card_filter_range, hper] using Nat.count_nth_of_infinite hinf k
    have h := Nat.nth_count ((hper _).mpr (Nat.nth_mem_of_infinite hinf k))
    rwa [Nat.count_add', sc, show Nat.count R 9 = 5 by decide +kernel] at h
  have hs (n : ℕ) (hn : 5 < n) : a n = a (n - 5) + 9 := by simp only [a, P_eq, show n - 1 = n - 5 - 1 + 5 by omega, h5]
  intro n hn
  rw [hs n (by omega), hs (n - 1) (by omega), show n - 1 - 5 = n - 6 by omega]; push_cast; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a028841.main := by
  refine ⟨?_, rec_a⟩
  have ae (n v : ℕ) (hv : R v) (hc : Nat.count R v = n - 1) : a n = v := by rw [a, P_eq, ← hc, Nat.nth_count hv]
  have hN : (X * (1 + X + X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 + X ^ 5) : ℚ⟦X⟧) =
      C 1 * X ^ 1 + C 1 * X ^ 2 + C 1 * X ^ 3 + C 2 * X ^ 4 + C 3 * X ^ 5 + C 1 * X ^ 6 := by simp only [map_ofNat, map_one]; ring
  rw [hN, show ∀ A : ℚ⟦X⟧, A * ((1 - X) ^ 2 * (1 + X + X ^ 2 + X ^ 3 + X ^ 4)) = A - A * X ^ 1 - A * X ^ 5 + A * X ^ 6 from fun _ => by ring]
  ext n
  simp only [map_sub, map_add, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge n 7 with hn | hn
  · have h1 := ae 1 1 (by decide) (by decide +kernel); have h2 := ae 2 2 (by decide) (by decide +kernel)
    have h3 := ae 3 3 (by decide) (by decide +kernel); have h4 := ae 4 5 (by decide) (by decide +kernel)
    have h5 := ae 5 8 (by decide) (by decide +kernel); have h6 := ae 6 10 (by decide) (by decide +kernel)
    interval_cases n <;> simp [h1, h2, h3, h4, h5, h6] <;> norm_num
  · have hr : (a n : ℚ) = a (n - 1) + a (n - 5) - a (n - 6) := by exact_mod_cast rec_a n hn
    simp (disch := omega) [if_pos, if_neg]; linarith
