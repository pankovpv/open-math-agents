import OMAStatements.S_mo_151489

open scoped PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_151489.main := by
  intro F
  rintro ⟨P, Q, hQ0, hQF⟩
  let d : ℕ := Q.natDegree
  let N : ℕ := max P.natDegree d + 1
  have hrec : ∀ n : ℕ, N ≤ n →
      Q.coeff 0 * (if n.Prime then (1 : ℂ) else 0) +
        ∑ j ∈ Finset.Ico 1 (d + 1),
          Q.coeff j * (if (n - j).Prime then (1 : ℂ) else 0) = 0 := by
    intro n hn
    have hcoeff : PowerSeries.coeff n ((Q : ℂ⟦X⟧) * F) = PowerSeries.coeff n (P : ℂ⟦X⟧) :=
      congr_arg (PowerSeries.coeff n) hQF
    have hP0 : PowerSeries.coeff n (P : ℂ⟦X⟧) = 0 := by
      rw [Polynomial.coeff_coe]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hP0, PowerSeries.coeff_mul] at hcoeff
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (Q : ℂ⟦X⟧) * PowerSeries.coeff j F)] at hcoeff
    have hsub : Finset.range (d + 1) ⊆ Finset.range (n + 1) := by
      intro j hj
      rw [Finset.mem_range] at hj ⊢
      omega
    have htrim : ∑ j ∈ Finset.range (n + 1),
        PowerSeries.coeff j (Q : ℂ⟦X⟧) * PowerSeries.coeff (n - j) F =
        ∑ j ∈ Finset.range (d + 1),
        PowerSeries.coeff j (Q : ℂ⟦X⟧) * PowerSeries.coeff (n - j) F := by
      symm
      refine Finset.sum_subset hsub ?_
      intro j _ hjnot
      rw [Finset.mem_range] at hjnot
      have hqj : Q.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [Polynomial.coeff_coe, hqj]
    rw [htrim] at hcoeff
    have hsplit : Finset.range (d + 1) = insert 0 (Finset.Ico 1 (d + 1)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp)] at hcoeff
    simpa [F, Polynomial.coeff_coe, PowerSeries.coeff_mk] using hcoeff
  let w : ℕ → (Fin d → Bool) := fun n j => decide (n - (j.1 + 1)).Prime
  have hstep : ∀ m n : ℕ, N ≤ m → N ≤ n → w m = w n →
      (m.Prime ↔ n.Prime) ∧ w (m + 1) = w (n + 1) := by
    intro m n hm hn hw
    have hsum_eq :
        ∑ j ∈ Finset.Ico 1 (d + 1), Q.coeff j * (if (m - j).Prime then (1 : ℂ) else 0) =
        ∑ j ∈ Finset.Ico 1 (d + 1), Q.coeff j * (if (n - j).Prime then (1 : ℂ) else 0) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hidx : j - 1 < d := by omega
      have hjeq : (j - 1) + 1 = j := by omega
      have hwj := congr_fun hw ⟨j - 1, hidx⟩
      simp only [w, hjeq, decide_eq_decide] at hwj
      simp [hwj]
    have hmul : Q.coeff 0 * (if m.Prime then (1 : ℂ) else 0) =
        Q.coeff 0 * (if n.Prime then (1 : ℂ) else 0) := by
      have hm0 := hrec m hm
      have hn0 := hrec n hn
      rw [hsum_eq] at hm0
      linear_combination hm0 - hn0
    have hfeq : (if m.Prime then (1 : ℂ) else 0) = (if n.Prime then (1 : ℂ) else 0) :=
      mul_left_cancel₀ hQ0 hmul
    have hprime : m.Prime ↔ n.Prime := by
      by_cases hmp : m.Prime <;> by_cases hnp : n.Prime <;> simp [hmp, hnp] at hfeq ⊢
    refine ⟨hprime, ?_⟩
    funext j
    simp only [w]
    rcases j with ⟨j, hj⟩
    cases j with
    | zero =>
      simpa [decide_eq_decide] using hprime
    | succ j' =>
      have hwj := congr_fun hw ⟨j', by omega⟩
      have heq1 : m + 1 - (j' + 1 + 1) = m - (j' + 1) := by omega
      have heq2 : n + 1 - (j' + 1 + 1) = n - (j' + 1) := by omega
      simpa [w, heq1, heq2] using hwj
  obtain ⟨a, b, hab, hwab⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => w (N + k))
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm hwab.symm (lt_of_le_of_ne (le_of_not_gt hlt) hab.symm)
  let M : ℕ := N + a
  let T : ℕ := b - a
  have hT : 1 ≤ T := by omega
  have hw0 : w M = w (M + T) := by
    have hMT : M + T = N + b := by omega
    rw [hMT]
    exact hwab
  have hper_w : ∀ k : ℕ, w (M + k) = w (M + T + k) := by
    intro k
    induction k with
    | zero => simpa using hw0
    | succ k ih =>
      have hs := hstep (M + k) (M + T + k) (by omega) (by omega) ih
      simpa [Nat.add_assoc] using hs.2
  have hper : ∀ k : ℕ, (M + k).Prime ↔ (M + T + k).Prime := by
    intro k
    exact (hstep (M + k) (M + T + k) (by omega) (by omega) (hper_w k)).1
  have hper_mul : ∀ r k : ℕ, (M + k).Prime ↔ (M + k + r * T).Prime := by
    intro r
    induction r with
    | zero => intro k; simp
    | succ r ih =>
      intro k
      have h1 := ih k
      have h2 := hper (k + r * T)
      have heq1 : M + (k + r * T) = M + k + r * T := by ring
      have heq2 : M + T + (k + r * T) = M + k + (r + 1) * T := by ring
      rw [heq1, heq2] at h2
      exact h1.trans h2
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (max M 2)
  have hpM : M ≤ p := le_trans (le_max_left M 2) hpge
  have hp2 : 2 ≤ p := le_trans (le_max_right M 2) hpge
  have hk : M + (p - M) = p := Nat.add_sub_cancel' hpM
  have hp_comp : (M + (p - M) + p * T).Prime := (hper_mul p (p - M)).mp (hk.symm ▸ hp)
  have hprod : M + (p - M) + p * T = p * (1 + T) := by
    rw [hk]
    ring
  rw [hprod] at hp_comp
  exact Nat.not_prime_mul (by omega) (by omega) hp_comp
