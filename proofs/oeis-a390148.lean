import OMAStatements.S_oeis_a390148
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

open Finset OMA.S_oeis_a390148

theorem OMA.solution : type_of% @OMA.S_oeis_a390148.main := by
  intro r hr hgcd hdesc p hp hp3 k hk i hpi
  set S := univ.filter fun j : Fin 4 => j ≠ i ∧ p ^ k ∣ r j
  have hsub : S ⊆ univ.erase i := fun j hj => mem_erase.mpr ⟨(mem_filter.mp hj).2.1, mem_univ j⟩
  have hle : S.card ≤ 3 := (card_le_card hsub).trans (by simp)
  have h3 : S.card ≠ 3 := fun h => by
    have hEq := eq_of_subset_of_card_le hsub (by simp [h])
    have hd : p ∣ gcd4 r := Finset.dvd_gcd fun j _ =>
      dvd_trans (dvd_pow_self p hk.ne') (if hji : j = i then hji ▸ hpi else
        (mem_filter.mp (hEq ▸ mem_erase.mpr ⟨hji, mem_univ j⟩)).2.2)
    rw [hgcd] at hd; have := Nat.le_of_dvd (by omega) hd; have := hp.two_le; omega
  have h0 : S.card ≠ 0 := fun h => by
    have hEmp := card_eq_zero.mp h
    let x (j : Fin 4) := ∏ m ∈ univ.erase j, r m
    have hx j : 0 < x j := prod_pos fun m _ => hr m
    have heq : (∑ j, x j) ^ 2 = 3 * ∑ j, x j ^ 2 := by
      let P := ∏ m : Fin 4, r m
      have ht j : (P : ℚ) * (1 / (r j : ℚ)) = (x j : ℚ) := by
        have h1 : (r j : ℚ) ≠ 0 := by exact_mod_cast (hr j).ne'
        have h2 : (r j : ℚ) * (x j : ℚ) = P := by exact_mod_cast mul_prod_erase univ r (mem_univ j)
        rw [← h2]; field_simp
      have hQ := congrArg ((P : ℚ) ^ 2 * ·) hdesc
      rw [← mul_pow, mul_sum, mul_left_comm, mul_sum] at hQ
      simp_rw [← mul_pow, ht] at hQ
      exact_mod_cast (by push_cast; exact hQ : (((∑ j, x j) ^ 2 : ℕ) : ℚ) = ((3 * ∑ j, x j ^ 2 : ℕ) : ℚ))
    have hvi := (hp.pow_dvd_iff_le_factorization (hr i).ne').mp hpi
    have hMlt j (hji : j ≠ i) : (x i).factorization p < (x j).factorization p := by
      have hvj : (r j).factorization p < k := by
        by_contra hge
        have : j ∈ S := mem_filter.mpr ⟨mem_univ j, hji, (hp.pow_dvd_iff_le_factorization (hr j).ne').mpr (by omega)⟩
        rw [hEmp] at this; cases this
      have ht t : (r t).factorization p + (x t).factorization p = ∑ m : Fin 4, (r m).factorization p := by
        dsimp only [x]; rw [Nat.factorization_prod fun m _ => (hr m).ne']
        simpa [Finsupp.finsetSum_apply] using add_sum_erase univ (fun m => (r m).factorization p) (mem_univ t)
      have := ht i; have := ht j; omega
    set M := (x i).factorization p
    let y j := x j / p ^ M
    have hpy j : p ^ M * y j = x j := Nat.mul_div_cancel' <|
      (hp.pow_dvd_iff_le_factorization (hx j).ne').mpr (if hji : j = i then hji ▸ le_rfl else (hMlt j hji).le)
    have hny : ¬ p ∣ y i := fun hd => by
      have := (hp.pow_dvd_iff_le_factorization (hx i).ne').mp (by rw [pow_succ, ← hpy i]; exact Nat.mul_dvd_mul_left _ hd)
      omega
    have hyj j (hji : j ≠ i) : p ∣ y j := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos M)).mp <| by
      rw [← pow_succ, hpy j]; exact (hp.pow_dvd_iff_le_factorization (hx j).ne').mpr (hMlt j hji)
    have hyeq : (∑ j, y j) ^ 2 = 3 * ∑ j, y j ^ 2 := by
      refine Nat.eq_of_mul_eq_mul_left (pow_pos (pow_pos hp.pos M) 2) ?_
      rw [← mul_pow, mul_sum, mul_left_comm, mul_sum]
      simp_rw [← mul_pow, hpy, heq]
    set S1 := ∑ j ∈ univ.erase i, y j
    set S2 := ∑ j ∈ univ.erase i, y j ^ 2
    have hS1 : p ∣ S1 := dvd_sum fun j hj => hyj j (mem_erase.mp hj).1
    have hS2 : p ∣ S2 := dvd_sum fun j hj => dvd_pow (hyj j (mem_erase.mp hj).1) (by omega)
    rw [← add_sum_erase univ y (mem_univ i), ← add_sum_erase univ (fun j => y j ^ 2) (mem_univ i)] at hyeq
    have h2y : p ∣ 2 * y i ^ 2 := (Nat.dvd_add_left (dvd_mul_of_dvd_right hS2 3)).mp <|
      (show 2 * y i ^ 2 + 3 * S2 = 2 * y i * S1 + S1 ^ 2 by change (y i + S1) ^ 2 = 3 * (y i ^ 2 + S2) at hyeq; linarith) ▸
      dvd_add (dvd_mul_of_dvd_right hS1 _) (dvd_pow hS1 (by omega))
    rcases hp.dvd_mul.mp h2y with h2 | hy2
    · have := Nat.le_of_dvd (by omega) h2; have := hp.two_le; omega
    · exact hny (hp.dvd_of_dvd_pow hy2)
  omega
