import OMAStatements.S_oeis_a092287
open Finset OMA.S_oeis_a092287

private lemma pvp {p : ℕ} [Fact p.Prime] (s : Finset ℕ) (g : ℕ → ℕ) (hg : ∀ i ∈ s, g i ≠ 0) :
    padicValNat p (∏ i ∈ s, g i) = ∑ i ∈ s, padicValNat p (g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h2 : ∀ i ∈ s, g i ≠ 0 := fun i hi => hg i (mem_insert_of_mem hi)
    rw [prod_insert ha, sum_insert ha, padicValNat.mul (hg a (mem_insert_self a s)) (prod_ne_zero_iff.mpr h2), ih h2]

private lemma conj {p : ℕ} [hp : Fact p.Prime] (n m : ℕ) :
    padicValNat p (f n m) = ∑ i ∈ Icc 1 n, (n / p ^ i) * (m / p ^ i) := by
  have hg : ∀ j ∈ Icc 1 n, ∀ k ∈ Icc 1 m, Nat.gcd j k ≠ 0 := fun j hj k _ =>
    (Nat.gcd_pos_of_pos_left k (by simp at hj; omega)).ne'
  rw [f, pvp _ _ (fun j hj => prod_ne_zero_iff.mpr (hg j hj)),
    sum_congr rfl fun j hj => pvp _ _ (hg j hj)]
  have hc : ∀ j ∈ Icc 1 n, ∀ k ∈ Icc 1 m, padicValNat p (Nat.gcd j k) =
      ∑ i ∈ Icc 1 n, (if p ^ i ∣ j then 1 else 0) * (if p ^ i ∣ k then 1 else 0) := fun j hj k hk => by
    have hne := hg j hj k hk
    have hle : padicValNat p (Nat.gcd j k) ≤ n := by
      have h1 : p ^ padicValNat p (Nat.gcd j k) ≤ Nat.gcd j k := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) pow_padicValNat_dvd
      have h2 := Nat.lt_pow_self hp.out.one_lt (n := padicValNat p (Nat.gcd j k))
      have h3 := Nat.le_of_dvd (by simp at hj; omega) (Nat.gcd_dvd_left j k)
      have := (mem_Icc.mp hj).2; omega
    have hfilt : (Icc 1 n).filter (fun i => p ^ i ∣ Nat.gcd j k) = Icc 1 (padicValNat p (Nat.gcd j k)) := by
      ext i; simp only [mem_filter, mem_Icc, padicValNat_dvd_iff_le hne]; omega
    rw [show padicValNat p (Nat.gcd j k) = ((Icc 1 n).filter (fun i => p ^ i ∣ Nat.gcd j k)).card by
      rw [hfilt, Nat.card_Icc]; omega, card_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h1 : p ^ i ∣ j <;> by_cases h2 : p ^ i ∣ k <;> simp [h1, h2, Nat.dvd_gcd_iff]
  rw [sum_congr rfl fun j hj => sum_congr rfl fun k hk => hc j hj k hk]
  have hm (N d : ℕ) : ∑ x ∈ Icc 1 N, (if d ∣ x then 1 else 0) = N / d := by
    rw [← card_filter, show Icc 1 N = Ioc 0 N by ext; simp; omega, Nat.Ioc_filter_dvd_card_eq_div]
  simp_rw [sum_comm (s := Icc 1 m) (t := Icc 1 n)]
  rw [sum_comm]; simp_rw [← mul_sum, ← sum_mul, hm]

theorem OMA.solution : type_of% @OMA.S_oeis_a092287.main :=
  ⟨fun p hp n => by have := Fact.mk hp; simp only [conj, sq],
   fun p hp n m => by have := Fact.mk hp; exact conj n m⟩
