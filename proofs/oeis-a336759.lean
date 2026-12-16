import OMAStatements.S_oeis_a336759
import Mathlib

open Finset OMA.S_oeis_a336759

private lemma nines (l : ℕ) : 9 * repunit l + 1 = 10 ^ l := by
  induction l with | zero => rfl | succ l ih => rw [repunit, pow_succ, ← ih]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a336759.main := by
  classical
  intro n hn
  let b := Nat.log 10 (18 * n) + 1
  let v (i : ℕ) := 9 * repunit (n * b + i + 1)
  have inj : Function.Injective v := fun i j hij => by
    have e : 9 * repunit (n * b + i + 1) + 1 = 9 * repunit (n * b + j + 1) + 1 := congrArg (· + 1) hij
    simp only [nines, Nat.pow_right_inj (by decide : 1 < 10)] at e; omega
  let s := (range n).image v
  let m := ∑ x ∈ s, x
  have sumv : m = ∑ i ∈ range n, v i := sum_image fun _ _ _ _ eq => inj eq
  have hm : 10 ^ (n * b) ∣ m + n := by
    rw [show m + n = ∑ i ∈ range n, 10 ^ (n * b + i + 1) by rw [sumv]; simp [← nines, v, sum_add_distrib]]
    exact dvd_sum fun i _ => pow_dvd_pow 10 (by omega)
  have pos : 0 < m := lt_of_lt_of_le (by dsimp [v, repunit]; omega)
    (sumv ▸ single_le_sum (f := v) (fun i _ => Nat.zero_le (v i)) (mem_range.mpr hn : 0 ∈ range n))
  refine ⟨m, pos, ⟨s, fun x hx => ?_, rfl⟩, fun t ht => ?_⟩
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact ⟨9, n * b + i + 1, by decide, by decide, by omega, rfl⟩
  · by_contra! h
    choose! d l _ hd _ he using ht.1
    obtain ⟨j, hj, gap⟩ := exists_mem_notMem_of_card_lt_card
      (s := t.image fun x => l x / b) (t := range n) (by simpa using card_image_le.trans_lt h)
    have hjn := mem_range.mp hj
    let low (x : ℕ) := if l x / b < j then d x * 10 ^ l x else 0
    have hb : 0 < b := Nat.zero_lt_succ _
    have hw : 18 * n < 10 ^ b := Nat.lt_pow_succ_log_self (by decide) _
    have hmod : (9 * m + ∑ x ∈ t, d x) ≡ (∑ x ∈ t, low x) [MOD 10 ^ (j * b + b)] := by
      rw [← ht.2, mul_sum, ← sum_add_distrib]
      refine Nat.ModEq.sum fun x hx => ?_
      rw [show 9 * x + d x = d x * 10 ^ l x by nth_rw 1 [he x hx]; rw [← nines]; ring]
      by_cases sm : l x / b < j
      · simp only [low, if_pos sm]; rfl
      · have hlen := (Nat.le_div_iff_mul_le hb).mp (show j + 1 ≤ l x / b by have : l x / b ≠ j := fun eq => gap (mem_image.mpr ⟨x, hx, eq⟩); omega)
        simp only [low, if_neg sm]
        exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (pow_dvd_pow 10 (by simpa [Nat.add_mul] using hlen)) _)
    have ds : ∑ x ∈ t, d x ≤ 9 * t.card := by simpa [Nat.mul_comm] using sum_le_sum (s := t) hd
    have ls : ∑ x ∈ t, low x ≤ t.card * (9 * 10 ^ (j * b)) :=
      (sum_le_sum fun x hx => by
        dsimp [low]; split_ifs with sm
        · exact Nat.mul_le_mul (hd x hx) (Nat.pow_le_pow_right (by decide) ((Nat.div_lt_iff_lt_mul hb).mp sm).le)
        · omega).trans_eq (by simp)
    let c := 9 * n - ∑ x ∈ t, d x
    have div : 10 ^ (j * b + b) ∣ 9 * (m + n) := dvd_mul_of_dvd_right ((pow_dvd_pow 10 (by nlinarith)).trans hm) _
    have hm' := (hmod.add_right c).symm
    rw [show 9 * m + (∑ x ∈ t, d x) + c = 9 * (m + n) by dsimp [c]; omega] at hm'
    have dle := Nat.le_of_dvd (show 0 < (∑ x ∈ t, low x) + c by dsimp [c]; omega)
      (Nat.modEq_zero_iff_dvd.mp (hm'.trans (Nat.modEq_zero_iff_dvd.mpr div)))
    rw [pow_add] at dle
    have hp : 0 < 10 ^ (j * b) := by positivity
    have := Nat.mul_lt_mul_of_pos_right hw hp
    have : c ≤ 9 * n := Nat.sub_le _ _
    nlinarith [Nat.mul_le_mul_right (9 * 10 ^ (j * b)) h.le, Nat.mul_le_mul_left (9 * n) (show 1 ≤ 10 ^ (j * b) by omega)]
