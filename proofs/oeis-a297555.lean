import OMAStatements.S_oeis_a297555
-- Credit: @bnb9001

open OMA.S_oeis_a297555

private def b : ℕ → ℕ
  | 0 => 1 | 1 => 4 | 2 => 8 | 3 => 12 | n + 4 => 16 * b (n + 1) + 12

private lemma b_pos : ∀ n, 0 < b n
  | 0 | 1 | 2 | 3 => by decide
  | n + 4 => by show 0 < 16 * b (n + 1) + 12; omega

private lemma b_mod : ∀ n, 1 ≤ n → b n % 4 = 0
  | 1, _ | 2, _ | 3, _ => by decide
  | n + 4, _ => by show (16 * b (n + 1) + 12) % 4 = 0; omega

private lemma dv_step (y c d : ℕ) (hy : 0 < y) (hc : c < 4) (hd : d < 4) :
    dv (16 * y + (4 * c + d)) = (c - d) + ((y % 4 - c) + dv y) := by
  unfold dv
  have hd2 : Nat.digits 4 (16 * y + (4 * c + d)) = d :: c :: Nat.digits 4 y := by
    rw [Nat.digits_def' (by norm_num) (by omega), show (16 * y + (4 * c + d)) % 4 = d by omega,
      show (16 * y + (4 * c + d)) / 4 = 4 * y + c by omega, Nat.digits_def' (by norm_num) (by omega),
      show (4 * y + c) % 4 = c by omega, show (4 * y + c) / 4 = y by omega]
  rw [hd2, Nat.digits_def' (by norm_num) hy, dvList, dvList]

private lemma dv_lt16 (x : ℕ) (h0 : 0 < x) (h16 : x < 16) : dv x = x / 4 - x % 4 := by
  unfold dv
  rcases Nat.lt_or_ge x 4 with h4 | h4
  · rw [Nat.digits_def' (by norm_num) h0, show x / 4 = 0 by omega, Nat.digits_zero, dvList]; omega
  · rw [Nat.digits_def' (by norm_num) h0, Nat.digits_def' (by norm_num) (by omega : 0 < x / 4),
      show x / 4 / 4 = 0 by omega, Nat.digits_zero, dvList, dvList, Nat.mod_eq_of_lt (show x / 4 < 4 by omega)]; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a297555.main := by
  have dv_b (n : ℕ) : dv (b n) = n := by
    induction n using Nat.strong_induction_on with | _ n ih =>
    match n, ih with
    | 0, _ => exact dv_lt16 1 (by norm_num) (by norm_num)
    | 1, _ => exact dv_lt16 4 (by norm_num) (by norm_num)
    | 2, _ => exact dv_lt16 8 (by norm_num) (by norm_num)
    | 3, _ => exact dv_lt16 12 (by norm_num) (by norm_num)
    | n + 4, ih =>
      rw [show b (n + 4) = 16 * b (n + 1) + (4 * 3 + 0) from rfl,
        dv_step _ 3 0 (b_pos _) (by norm_num) (by norm_num), ih (n + 1) (by omega), b_mod (n + 1) (by omega)]; omega
  have b_min : ∀ n x, 0 < x → n ≤ dv x → b n ≤ x := fun n => by
    induction n using Nat.strong_induction_on with | _ n ih =>
    intro x hx hn
    have hb03 : b 0 = 1 ∧ b 1 = 4 ∧ b 2 = 8 ∧ b 3 = 12 := ⟨rfl, rfl, rfl, rfl⟩
    rcases Nat.lt_or_ge x 16 with hx16 | hx16
    · rw [dv_lt16 x hx hx16] at hn
      have : n ≤ 3 := by omega
      interval_cases n <;> omega
    · rcases Nat.lt_or_ge n 4 with hn4 | hn4
      · interval_cases n <;> omega
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        set y := x / 16; set c := x % 16 / 4; set d := x % 4
        have hstep := dv_step y c d (by omega) (by omega) (by omega)
        rw [show 16 * y + (4 * c + d) = x by omega] at hstep
        have hy4 := Nat.mod_lt y (by norm_num : 0 < 4)
        have hb := ih (m + 1) (by omega) y (by omega) (by omega)
        show 16 * b (m + 1) + 12 ≤ x
        rcases Nat.lt_or_ge (b (m + 1)) y with hlt | hge
        · omega
        · have hyeq : y = b (m + 1) := le_antisymm hge hb
          rw [show y % 4 = 0 by rw [hyeq]; exact b_mod _ (by omega), show dv y = m + 1 by rw [hyeq]; exact dv_b _] at hstep
          omega
  have a_eq : ∀ n, a n = (b n : ℤ) := fun n => by
    induction n using Nat.strong_induction_on with | _ n ih =>
    match n, ih with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    | 4, _ => decide
    | n + 5, ih =>
      show a (n + 4) + 16 * a (n + 2) - 16 * a (n + 1) = (b (n + 5) : ℤ)
      rw [ih (n + 4) (by omega), ih (n + 2) (by omega), ih (n + 1) (by omega),
        show b (n + 5) = 16 * b (n + 2) + 12 from rfl, show b (n + 4) = 16 * b (n + 1) + 12 from rfl]
      push_cast; ring
  intro n; rw [a_eq, Int.toNat_natCast]; exact ⟨⟨b_pos n, dv_b n⟩, fun x ⟨hx, hdv⟩ => b_min n x hx hdv.ge⟩
