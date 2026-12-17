import OMAStatements.S_oeis_a191450

-- Credit: @bnb9001
open OMA.S_oeis_a191450

private lemma a_eq (n : ℕ) : A032766 n = n + n / 2 := by
  have fsm : StrictMono (fun k : ℕ => k + k / 2) := strictMono_nat_of_lt_succ fun _ => by omega
  have hinf : (Set.ofPred fun x : ℕ => x % 3 = 0 ∨ x % 3 = 1).Infinite :=
    Set.infinite_of_injective_forall_mem fsm.injective fun k => by show (k + k / 2) % 3 = 0 ∨ (k + k / 2) % 3 = 1; omega
  refine (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (fun k => k + k / 2) ?_ ?_ (fsm.strictMonoOn _)
    fun hf => absurd hf hinf).symm
  · intro x hx; have : x % 3 = 0 ∨ x % 3 = 1 := hx
    exact ⟨2 * (x / 3) + x % 3, fun hf => absurd hf hinf, by dsimp; omega⟩
  · intro j _; show (j + j / 2) % 3 = 0 ∨ (j + j / 2) % 3 = 1; omega

private lemma t_eq (n : ℕ) (hn : 1 ≤ n) : t n = n + n / 2 := by
  have inT (x : ℕ) : InT x ↔ 0 < x ∧ x % 3 ≠ 2 :=
    ⟨fun ⟨h0, h⟩ => ⟨h0, fun h2 => h (x / 3 + 1) (by omega) (by omega)⟩, fun ⟨h0, h2⟩ => ⟨h0, fun _ _ _ => h2 (by omega)⟩⟩
  have gsm : StrictMono (fun i : ℕ => (i + 1) + (i + 1) / 2) := strictMono_nat_of_lt_succ fun _ => by omega
  have hinf : (Set.ofPred InT).Infinite :=
    Set.infinite_of_injective_forall_mem gsm.injective fun k => by show InT ((k + 1) + (k + 1) / 2); rw [inT]; omega
  unfold t
  have := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (x := n - 1) (fun i => (i + 1) + (i + 1) / 2)
    (fun x hx => by have := (inT x).mp hx; exact ⟨2 * (x / 3) + x % 3 - 1, fun hf => absurd hf hinf, by dsimp; omega⟩)
    (fun j _ => by show InT ((j + 1) + (j + 1) / 2); rw [inT]; omega) (gsm.strictMonoOn _) (fun hf => absurd hf hinf)
  rw [← this]; dsimp; rw [Nat.sub_add_cancel hn]

theorem OMA.solution : type_of% @OMA.S_oeis_a191450.main := fun n k hn hk => by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have iter (v : ℕ) (hv : 1 ≤ v) : ∀ j, 2 * ((s^[j] v : ℕ) : ℤ) = (2 * v - 1) * 3 ^ j + 1 ∧ 1 ≤ s^[j] v := fun j => by
    induction j with
    | zero => simp; omega
    | succ j ih =>
      rw [Function.iterate_succ_apply']; unfold s at *
      refine ⟨?_, by omega⟩
      rw [Nat.cast_sub (by omega)]; push_cast; rw [pow_succ]; linear_combination 3 * ih.1
  unfold D; rw [Nat.add_sub_cancel, t_eq n hn, a_eq]
  obtain ⟨h1, _⟩ := iter (n + n / 2) (by omega) j
  rw [show (3 + (2 * ((n + n / 2 : ℕ) : ℤ) - 1) * 3 ^ (j + 1)) = 6 * ((s^[j] (n + n / 2) : ℕ) : ℤ) by
    rw [pow_succ]; linear_combination (-3) * h1, Int.mul_ediv_cancel_left _ (by norm_num)]
