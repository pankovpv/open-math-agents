import OMAStatements.S_oeis_a319674
-- Credit: @STARDUSTLC666

open OMA.S_oeis_a319674

private def bv (q : ℤ) : ℕ → ℤ
  | 0 => -9 * q | 1 => 1 - 3 * q | 2 => 3 + 3 * q | 3 => 6 + 9 * q | 4 => 2 + 3 * q | _ => -3 - 3 * q

private def pa (b c j : ℕ) : ℕ := 6 * (j / 2) + if j % 2 = 0 then b else c

private lemma pairNth {b c : ℕ} (bc : b < c) (c6 : c < 6) (j : ℕ) :
    Nat.nth (fun x => x % 6 = b ∨ x % 6 = c) j = pa b c j := by
  have mono : StrictMono (pa b c) := strictMono_nat_of_lt_succ fun k => by simp only [pa]; split <;> split <;> omega
  have mem (i : ℕ) : pa b c i % 6 = b ∨ pa b c i % 6 = c := by unfold pa; split <;> omega
  have onto (x : ℕ) (hx : x % 6 = b ∨ x % 6 = c) : x ∈ Set.range (pa b c) := by
    rcases hx with h | h
    · exact ⟨2 * (x / 6), by unfold pa; split <;> omega⟩
    · exact ⟨2 * (x / 6) + 1, by unfold pa; split <;> omega⟩
  have inf : (Set.ofPred (fun x : ℕ => x % 6 = b ∨ x % 6 = c)).Infinite :=
    (Set.infinite_range_of_injective mono.injective).mono (by rintro _ ⟨i, rfl⟩; exact mem i)
  have h := Nat.nth_comp_of_strictMono (n := j) mono onto (fun hf => (inf hf).elim)
  rw [Nat.nth_of_forall fun i _ => mem i] at h; exact h.symm

theorem OMA.solution : type_of% @OMA.S_oeis_a319674.main := by
  have closed (n : ℕ) : a n = bv (n / 6 : ℕ) (n % 6) := by
    induction n with
    | zero => norm_num [a, bv]
    | succ n ih =>
      have st : a (n + 1) = a n + ((n : ℤ) + 1) * if n % 6 < 3 then 1 else -1 := by
        simp only [a, Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega), Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [neg_one_pow_eq_pow_mod_two]; split
        · rw [show n / 3 % 2 = 0 by omega, pow_zero]
        · rw [show n / 3 % 2 = 1 by omega, pow_one]
      have dv : (n + 1) / 6 = n / 6 + if n % 6 = 5 then 1 else 0 := by split <;> omega
      rw [st, ih, dv, show (n + 1) % 6 = (n % 6 + 1) % 6 by omega, Nat.cast_add]
      have hd : (n : ℤ) = 6 * (n / 6 : ℕ) + (n % 6 : ℕ) := by omega
      have hb := Nat.mod_lt n (by decide : 0 < 6)
      generalize n % 6 = r at hd hb ⊢; interval_cases r <;> norm_num [bv] at * <;> omega
  have rk {b c m n : ℕ} (bc : b < c) (c6 : c < 6) (hm : 1 ≤ m)
      (h : Nat.nth (fun x => x % 6 = b ∨ x % 6 = c) (m - 1) = n) :
      (n % 6 = b ∧ m % 2 = 1) ∨ (n % 6 = c ∧ m % 2 = 0) := by
    rw [pairNth bc c6, pa] at h; split at h <;> omega
  have ms {b c n : ℕ} (bc : b < c) (c6 : c < 6)
      (h : ∀ m, 1 ≤ m → Nat.nth (fun x => x % 6 = b ∨ x % 6 = c) (m - 1) ≠ n) : n % 6 ≠ b ∧ n % 6 ≠ c :=
    ⟨fun hb => h (2 * (n / 6) + 1) (by omega) (by rw [pairNth bc c6, pa]; split <;> omega),
     fun hc => h (2 * (n / 6) + 2) (by omega) (by rw [pairNth bc c6, pa]; split <;> omega)⟩
  intro n hn
  have hsg : (0 < a n → (n % 6 = 2 ∧ 2 * a n = (n : ℤ) + 4) ∨ (n % 6 = 3 ∧ 2 * a n = 3 * ((n : ℤ) + 1)) ∨ (n % 6 = 4 ∧ 2 * a n = n)) ∧
      (a n < 0 → (n % 6 = 0 ∧ 2 * a n = -3 * n) ∨ (n % 6 = 1 ∧ 2 * a n = 3 - n) ∨ (n % 6 = 5 ∧ 2 * a n = -(n : ℤ) - 1)) := by
    have hf := closed n
    have hd : (n : ℤ) = 6 * (n / 6 : ℕ) + (n % 6 : ℕ) := by omega
    have hb := Nat.mod_lt n (by decide : 0 < 6)
    generalize n % 6 = r at hf hd hb ⊢; interval_cases r <;> norm_num [bv] at hf ⊢ <;> omega
  refine ⟨fun hp => ⟨fun m hm he => ?_, fun ab => ?_⟩, fun hn' => ⟨fun m hm he => ?_, fun ab => ?_⟩⟩
  · have := hsg.1 hp; have := rk (b := 2) (c := 4) (by decide) (by decide) hm he
    have hi : 2 * a n = (n : ℤ) + 4 * (m % 2 : ℕ) := by omega
    generalize m % 2 = bit at hi ⊢
    have hq := congrArg (fun z : ℤ => (z : ℚ)) hi; push_cast at hq ⊢; linarith
  · have := hsg.1 hp; have := ms (b := 2) (c := 4) (by decide) (by decide) ab
    have hq : 2 * (a n : ℚ) = 3 * ((n : ℚ) + 1) := by exact_mod_cast (show 2 * a n = 3 * ((n : ℤ) + 1) by omega)
    linarith
  · have := hsg.2 hn'; have := rk (b := 1) (c := 5) (by decide) (by decide) hm he
    have hi : 2 * a n = -(n : ℤ) - 1 + 4 * (m % 2 : ℕ) := by omega
    generalize m % 2 = bit at hi ⊢
    have hq := congrArg (fun z : ℤ => (z : ℚ)) hi; push_cast at hq ⊢; linarith
  · have := hsg.2 hn'; have := ms (b := 1) (c := 5) (by decide) (by decide) ab
    have hq : 2 * (a n : ℚ) = -3 * (n : ℚ) := by exact_mod_cast (show 2 * a n = -3 * (n : ℤ) by omega)
    linarith
