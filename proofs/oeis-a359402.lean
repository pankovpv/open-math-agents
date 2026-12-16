import OMAStatements.S_oeis_a359402

open Finset

private lemma gen (L : ℕ) (y : ℕ → ℝ) :
    (∑ i ∈ range L, ((i : ℝ) + 1) * y i = ∑ i ∈ range L, ((L : ℝ) - i) * y i) ↔
    ∃ a : ℝ, ∀ b m : ℝ, (∑ i ∈ range L, (y i - (a + 0 * ((i : ℝ) + 1))) ^ 2) ≤
      ∑ i ∈ range L, (y i - (b + m * ((i : ℝ) + 1))) ^ 2 := by
  have hG (k : ℕ) : (∑ i ∈ range k, ((i : ℝ) + 1)) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
    induction k with | zero => simp | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
  have hSv : (∑ i ∈ range L, ((i : ℝ) + 1 - ((L : ℝ) + 1) / 2)) = 0 := by
    rw [sum_sub_distrib, hG, sum_const, card_range, nsmul_eq_mul]; ring
  have hkey (a b m : ℝ) :
      (∑ i ∈ range L, (y i - (b + m * ((i : ℝ) + 1))) ^ 2) - (∑ i ∈ range L, (y i - (a + 0 * ((i : ℝ) + 1))) ^ 2) =
      (∑ i ∈ range L, ((b + m * (((L : ℝ) + 1) / 2) - a) ^ 2 + m ^ 2 * ((i : ℝ) + 1 - ((L : ℝ) + 1) / 2) ^ 2)) +
      (-2 * (b + m * (((L : ℝ) + 1) / 2) - a)) * (∑ i ∈ range L, (y i - a)) +
      (-2 * m) * (∑ i ∈ range L, ((i : ℝ) + 1 - ((L : ℝ) + 1) / 2) * y i) +
      (2 * m * a + 2 * (b + m * (((L : ℝ) + 1) / 2) - a) * m) * (∑ i ∈ range L, ((i : ℝ) + 1 - ((L : ℝ) + 1) / 2)) := by
    rw [← sum_sub_distrib]; simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  have hbal : (∑ i ∈ range L, ((i : ℝ) + 1) * y i) - (∑ i ∈ range L, ((L : ℝ) - i) * y i) =
      2 * ∑ i ∈ range L, ((i : ℝ) + 1 - ((L : ℝ) + 1) / 2) * y i := by
    rw [← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  constructor
  · intro h
    have hC : (∑ i ∈ range L, ((i : ℝ) + 1 - ((L : ℝ) + 1) / 2) * y i) = 0 := by linarith
    refine ⟨(∑ i ∈ range L, y i) / L, fun b m => ?_⟩
    have hSu : (∑ i ∈ range L, (y i - (∑ i ∈ range L, y i) / L)) = 0 := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      rcases Nat.eq_zero_or_pos L with h0 | h0
      · simp [h0]
      · have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0.ne'
        field_simp; ring
    have k := hkey ((∑ i ∈ range L, y i) / L) b m
    rw [hSu, hC, hSv] at k
    have hnn : 0 ≤ ∑ i ∈ range L, ((b + m * (((L : ℝ) + 1) / 2) - (∑ i ∈ range L, y i) / L) ^ 2 +
        m ^ 2 * ((i : ℝ) + 1 - ((L : ℝ) + 1) / 2) ^ 2) := sum_nonneg fun _ _ => by positivity
    linarith
  · rintro ⟨a, ha⟩
    set C := ∑ i ∈ range L, ((i : ℝ) + 1 - ((L : ℝ) + 1) / 2) * y i
    set V := ∑ i ∈ range L, ((i : ℝ) + 1 - ((L : ℝ) + 1) / 2) ^ 2
    have hV : 0 ≤ V := sum_nonneg fun _ _ => by positivity
    have hd : V + 1 ≠ 0 := by linarith
    let t := C / (V + 1)
    have ht : C = t * (V + 1) := by dsimp [t]; field_simp
    have k := hkey a (a - t * (((L : ℝ) + 1) / 2)) t
    rw [show a - t * (((L : ℝ) + 1) / 2) + t * (((L : ℝ) + 1) / 2) - a = 0 by ring, hSv] at k
    have hsum : (∑ i ∈ range L, ((0 : ℝ) ^ 2 + t ^ 2 * ((i : ℝ) + 1 - ((L : ℝ) + 1) / 2) ^ 2)) = t ^ 2 * V := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [hsum] at k
    have hle := ha (a - t * (((L : ℝ) + 1) / 2)) t
    have h1 : 0 ≤ t ^ 2 * V - 2 * (t * C) := by linarith
    have e : t * C = t ^ 2 * V + t ^ 2 := by rw [ht]; ring
    have h2 : t ^ 2 = 0 := le_antisymm (by linarith [mul_nonneg (sq_nonneg t) hV]) (sq_nonneg t)
    have h3 : t = 0 := (pow_eq_zero_iff two_ne_zero).mp h2
    have hC0 : C = 0 := by rw [ht, h3]; ring
    linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a359402.main := fun n =>
  gen (OMA.S_oeis_a359402.binaryWord n).length fun i => ((OMA.S_oeis_a359402.binaryWord n).getD i 0 : ℕ)
