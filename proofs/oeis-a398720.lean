import OMAStatements.S_oeis_a398720

-- Credit: @bnb9001, @follperson.

open Finset OMA.S_oeis_a398720

theorem OMA.solution : type_of% @OMA.S_oeis_a398720.main := by
  intro n hn
  let pm (σ : Equiv.Perm (Fin n)) : Fin n → Fin n → Bool := fun i j => decide (σ i ≠ j)
  have htot (M : Fin n → Fin n → Bool) : totOnes M = ∑ i, rowOnes M i := by
    rw [totOnes, card_filter, Fintype.sum_prod_type]; exact sum_congr rfl fun _ _ => (card_filter _ _).symm
  have hrpm σ i : rowOnes (pm σ) i = n - 1 := by
    rw [rowOnes, show (univ.filter fun j => pm σ i j = true) = univ.erase (σ i) by
      ext j; simp [pm, ne_comm], card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hcpm σ j : colOnes (pm σ) j = n - 1 := by
    rw [colOnes, show (univ.filter fun i => pm σ i j = true) = univ.erase (σ.symm j) by
      ext i; simp only [pm, mem_filter, mem_univ, true_and, decide_eq_true_eq, mem_erase, ne_eq, and_true]
      exact ⟨fun h hi => h (by simp [hi]), fun h hi => h (by simp [← hi])⟩,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hinj : Function.Injective pm := fun σ τ h => Equiv.ext fun i => by
    have := congrFun (congrFun h i) (σ i); simp [pm] at this; exact this.symm
  have hev1 : Even (n - 1) := by obtain ⟨t, rfl⟩ := hn; exact ⟨t, by omega⟩
  have hev : 2 * (n * (n - 1) / 2) = n * (n - 1) := by obtain ⟨t, ht⟩ := hev1.mul_left n; omega
  have hset : (univ.filter fun M : Fin n → Fin n → Bool =>
      totOnes M = 2 * (n * (n - 1) / 2) ∧ (∀ i, Even (rowOnes M i)) ∧ ∀ j, Even (colOnes M j)) =
      (univ : Finset (Equiv.Perm (Fin n))).image pm := by
    ext M; simp only [mem_filter, mem_univ, true_and, mem_image]
    refine ⟨fun ⟨h1, hr, hc⟩ => ?_, fun ⟨σ, hσ⟩ => by
      subst hσ; exact ⟨by rw [hev, htot]; simp [hrpm], fun i => by rw [hrpm]; exact hev1, fun j => by rw [hcpm]; exact hev1⟩⟩
    have hrb i : rowOnes M i ≤ n - 1 := by
      have hle : rowOnes M i ≤ n := by simpa [rowOnes] using card_filter_le univ (fun j => M i j = true)
      obtain ⟨t, ht⟩ := hr i; obtain ⟨k, hk⟩ := hn; omega
    have hrf i : rowOnes M i = n - 1 :=
      (sum_eq_sum_iff_of_le fun j _ => hrb j).1 (by simpa [← htot] using h1.trans hev) i (mem_univ i)
    have huniq i : (univ.filter fun j => M i j = false).card = 1 := by
      have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (p := fun j => M i j = true)
      simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at h
      change rowOnes M i + _ = n at h; have := hn.pos; rw [hrf] at h; omega
    choose f hf using fun i => card_eq_one.1 (huniq i)
    have hz i j : M i j = false ↔ j = f i := by simpa using congrArg (j ∈ ·) (hf i)
    have hsurj : Function.Surjective f := fun j => by
      by_contra! h
      have hcol : colOnes M j = n := by
        have hall i : M i j = true := by
          have hf : M i j ≠ false := fun e => h i ((hz i j).1 e).symm
          simpa only [Bool.not_eq_false] using hf
        simp [colOnes, hall]
      obtain ⟨s, hs⟩ := hcol ▸ hc j; obtain ⟨r, hr⟩ := hn; omega
    refine ⟨Equiv.ofBijective f hsurj.bijective_of_finite, funext fun i => funext fun j => ?_⟩
    change decide (f i ≠ j) = M i j
    by_cases hj : j = f i
    · simp [hj, (hz i (f i)).2 rfl]
    · have : M i j = true := by simpa only [Bool.not_eq_false] using (hz i j).not.2 hj
      simp [this, Ne.symm hj]
  rw [T, hset, card_image_of_injective _ hinj, card_univ, Fintype.card_perm, Fintype.card_fin]
