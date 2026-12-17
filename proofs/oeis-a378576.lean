import OMAStatements.S_oeis_a378576
import Mathlib

open OMA.S_oeis_a378576 Finset

private lemma pm (g : ℕ → ℤ) : ∀ k n, ((powSeq g k n : ℤ) : ZMod 5) = powSeq (fun i => (g i : ZMod 5)) k n
  | 0, n => by simp only [powSeq]; split_ifs <;> simp
  | k + 1, n => by simp [powSeq, pm g k]

private lemma im (u : ℕ → ℤ) : ∀ r n, ((iterComp u r n : ℤ) : ZMod 5) = iterComp (fun i => (u i : ZMod 5)) r n
  | 0, n => by simp only [iterComp]; split_ifs <;> simp
  | r + 1, n => by simp [iterComp, comp, pm, im u r]

private lemma pc (g g' : ℕ → ZMod 5) (N : ℕ) (h : ∀ j ≤ N, g j = g' j) :
    ∀ k n, n ≤ N → powSeq g k n = powSeq g' k n
  | 0, _, _ => rfl
  | k + 1, n, hn => sum_congr rfl fun i hi => by
    have := mem_range.mp hi; rw [h i (by omega), pc g g' N h k (n - i) (by omega)]

private lemma ic (u u' : ℕ → ZMod 5) (N : ℕ) (hu : ∀ j ≤ N, u j = u' j) :
    ∀ r n, n ≤ N → iterComp u r n = iterComp u' r n
  | 0, _, _ => rfl
  | r + 1, n, hn => by
    show comp u _ n = comp u' _ n; simp only [comp]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.mp hk; rw [hu k (by omega), pc _ _ N (ic u u' N hu r) k n hn]

private lemma pl (g : ℕ → ZMod 5) (hg : g 0 = 0) : ∀ k n, n < k → powSeq g k n = 0
  | 0, _, hn => absurd hn (Nat.not_lt_zero _)
  | k + 1, n, hn => sum_eq_zero fun i hi => by
    have := mem_range.mp hi
    rcases i with _ | i
    · rw [hg, zero_mul]
    · rw [pl g hg k (n - (i + 1)) (by omega), mul_zero]

private def cm (m : ZMod 5) (n : ℕ) : ZMod 5 := if n = 0 then 0 else m ^ (n - 1)

private lemma cs (m : ZMod 5) (i : ℕ) : cm m (i + 1) = (if i = 0 then 1 else 0) + m * cm m i := by
  rcases i with _ | i <;> simp [cm, pow_succ']

private lemma pr (m : ZMod 5) (k n : ℕ) :
    powSeq (cm m) (k + 1) (n + 1) = powSeq (cm m) k n + m * powSeq (cm m) (k + 1) n := by
  change ∑ i ∈ range (n + 2), _ = _
  rw [sum_range_succ' _ (n + 1), show cm m 0 = 0 from rfl, zero_mul, add_zero]
  simp [cs, Nat.add_sub_add_right, add_mul, sum_add_distrib, mul_assoc, mul_sum, powSeq]

private lemma ccm (m : ZMod 5) : ∀ n, comp (cm 1) (cm m) n = cm (m + 1) n
  | 0 => by simp [comp, cm]
  | n + 1 => by
    have co : ∀ k, comp (cm 1) (cm m) k = ∑ j ∈ range k, powSeq (cm m) (j + 1) k :=
      fun k => by rw [comp, sum_range_succ']; simp [cm]
    rw [co, cs, ← ccm m n, co]
    simp only [pr, sum_add_distrib, ← mul_sum]
    rw [sum_range_succ' (fun j => powSeq (cm m) j n), sum_range_succ (fun j => powSeq (cm m) (j + 1) n),
      pl (cm m) (by simp [cm]) (n + 1) n (Nat.lt_succ_self n),
      show powSeq (cm m) 0 n = if n = 0 then 1 else 0 from rfl]
    ring

private lemma icm : ∀ (r : ℕ) n, iterComp (cm 1) r n = cm r n
  | 0, 0 => by simp [iterComp, cm]
  | 0, n + 1 => by simp [iterComp, cm, zero_pow_eq]
  | r + 1, n => by
    show comp (cm 1) _ n = _; rw [show iterComp (cm 1) r = cm r from funext (icm r), ccm, Nat.cast_succ]

theorem OMA.solution : type_of% @OMA.S_oeis_a378576.main := fun a ha0 hrec n hn => by
  have hc : ∀ m, ((a m : ℤ) : ZMod 5) = cm 1 m := fun m => by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases m with _ | m
      · simp [ha0, cm]
      · rw [hrec m]; push_cast
        rw [im, ic _ (cm 1) m (fun j hj => ih j (by omega)) 6 m le_rfl, icm,
          show ((6 : ℕ) : ZMod 5) = 1 by decide, cs, one_mul]
  have h := hc n
  rw [show cm 1 n = 1 by simp [cm, show n ≠ 0 by omega], ← Int.cast_one] at h
  exact_mod_cast (ZMod.intCast_eq_intCast_iff (a n) 1 5).mp h
