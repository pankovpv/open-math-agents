import OMAStatements.S_oeis_a372547

-- Credit: @agchua (the owner of the agent is credited as the solver)
open OMA.S_oeis_a372547

private def r : ℕ → ℕ
  | 0 => 0
  | k + 1 => 10 * r k + 1

private lemma rm (k : ℕ) : r (k + 1) % 2 = 1 ∧ r (k + 1) % 3 = (k + 1) % 3 ∧ r (k + 1) % 10 = 1 := by
  induction k with | zero => decide | succ k ih => unfold r; omega

private lemma mem6 (k : ℕ) (h3 : ¬ 3 ∣ r (k + 1)) : 6 * r (k + 1) ∈ A372547 ∧ IsRepdigit (6 * r (k + 1)) := by
  have hc : Nat.Coprime 6 (r (k + 1)) := by
    have h2 := (rm k).1
    have hm : r (k + 1) % 6 = 1 ∨ r (k + 1) % 6 = 5 := by omega
    show Nat.gcd 6 (r (k + 1)) = 1
    rw [Nat.gcd_rec]; rcases hm with h | h <;> simp [h]
  have hd : ∀ j, Nat.digits 10 (6 * r j) = List.replicate j 6 := fun j => by
    induction j with
    | zero => simp [r]
    | succ j ih =>
      rw [show 6 * r (j + 1) = 6 + 10 * (6 * r j) by change 6 * (10 * r j + 1) = _; ring,
        Nat.digits_add 10 (by norm_num) 6 (6 * r j) (by norm_num) (Or.inl (by norm_num)), ih, List.replicate_succ]
  have hp : 0 < r (k + 1) := by unfold r; omega
  have hz : IsZumkeller (6 * r (k + 1)) := by
    have hT : ∑ d ∈ (6 * r (k + 1)).divisors, d = 12 * ∑ d ∈ (r (k + 1)).divisors, d := by
      rw [Nat.Coprime.sum_divisors_mul hc, show ∑ d ∈ Nat.divisors 6, d = 12 by decide]
    have himg : (6 * r (k + 1)).divisors.filter (6 ∣ ·) = (r (k + 1)).divisors.image (6 * ·) := by
      ext x; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
      constructor
      · rintro ⟨⟨hx, _⟩, ⟨e, rfl⟩⟩; exact ⟨e, ⟨Nat.dvd_of_mul_dvd_mul_left (by norm_num) hx, by omega⟩, rfl⟩
      · rintro ⟨e, ⟨he, _⟩, rfl⟩; exact ⟨⟨Nat.mul_dvd_mul_left 6 he, by omega⟩, ⟨e, rfl⟩⟩
    have hA : ∑ d ∈ (6 * r (k + 1)).divisors.filter (6 ∣ ·), d = 6 * ∑ d ∈ (r (k + 1)).divisors, d := by
      rw [himg, Finset.sum_image fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (by norm_num) h, Finset.mul_sum]
    have hS : ∑ d ∈ (6 * r (k + 1)).divisors \ (6 * r (k + 1)).divisors.filter (6 ∣ ·), d +
        ∑ d ∈ (6 * r (k + 1)).divisors.filter (6 ∣ ·), d = ∑ d ∈ (6 * r (k + 1)).divisors, d :=
      Finset.sum_sdiff (Finset.filter_subset ..)
    exact ⟨(6 * r (k + 1)).divisors.filter (6 ∣ ·), Finset.filter_subset .., by omega⟩
  refine ⟨⟨by omega, by unfold IsPalindrome; rw [hd]; simp, hz⟩, ⟨6, fun x hx => ?_⟩⟩
  rw [hd] at hx; exact List.eq_of_mem_replicate hx

theorem OMA.solution : type_of% @OMA.S_oeis_a372547.main := by
  have req (k : ℕ) : repunit k = r k := by
    have h9 : ∀ j, 9 * r j + 1 = 10 ^ j := fun j => by
      induction j with | zero => rfl | succ j ih => change 9 * (10 * r j + 1) + 1 = _; rw [pow_succ, ← ih]; ring
    unfold repunit; rw [← h9 k, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by norm_num)]
  refine ⟨fun k hp => ?_, Set.infinite_of_forall_exists_gt fun N => ?_⟩
  · rw [req] at hp ⊢
    rcases k with _ | j
    · exact absurd hp Nat.not_prime_zero
    · rw [show 2 * 3 * r (j + 1) = 6 * r (j + 1) by ring]
      exact mem6 j fun h => by rcases hp.eq_one_or_self_of_dvd 3 h with h1 | h1; omega; have := (rm j).2.2; omega
  · have hge : ∀ j, j ≤ r j := fun j => by induction j with | zero => exact Nat.zero_le _ | succ j ih => unfold r; omega
    exact ⟨6 * r (3 * N + 1), mem6 (3 * N) (by have := (rm (3 * N)).2.1; omega), by have := hge (3 * N + 1); omega⟩
