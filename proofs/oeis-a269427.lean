import OMAStatements.S_oeis_a269427
open Finset OMA.S_oeis_a269427

-- Problem: A269427: a(1) = 1, a(n) counts m < n for which n == a(m) (mod m).
-- Upstream: formal-conjectures statements/oeis-a269427.lean:0 (declaration OMA.S_oeis_a269427.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)

private def F (n : ℕ) (g : ∀ m, m < n → ℕ) : ℕ :=
  if n ≤ 1 then 1 else ((Ico 1 n).filter fun m => n % m = (if h : m < n then g m h else 0) % m).card

private noncomputable def f : ℕ → ℕ := WellFounded.fix (C := fun _ => ℕ) wellFounded_lt F

theorem OMA.solution : type_of% @OMA.S_oeis_a269427.main := by
  refine ⟨⟨f, ?_, fun n hn => ?_⟩, fun a ⟨_, hrec⟩ B => ?_⟩
  · rw [f, WellFounded.fix_eq]; simp [F]
  · rw [f, WellFounded.fix_eq, F, if_neg (by omega)]
    exact congrArg card (filter_congr fun m hm => by rw [dif_pos (mem_Ico.mp hm).2])
  · set s := Nat.nth Nat.Prime
    have hp := Nat.prime_nth_prime
    have hi : Function.Injective s := Nat.nth_injective Nat.infinite_setOfPred_prime
    obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset (fun i => a (s i)) s (range (B + 1))
      (fun i _ => (hp i).ne_zero) fun i _ j _ h => (Nat.coprime_primes (hp i) (hp j)).mpr fun e => h (hi e)
    set P := ∏ i ∈ range (B + 1), s i
    have hP : 0 < P := prod_pos fun i _ => (hp i).pos
    have hsP : ∀ i ∈ range (B + 1), s i ∣ P := fun i hi => dvd_prod_of_mem s hi
    refine ⟨k + 2 * P, by omega, ?_⟩
    rw [hrec (k + 2 * P) (by omega)]
    have hsub : (range (B + 1)).image s ⊆ (Ico 1 (k + 2 * P)).filter fun m => (k + 2 * P) % m = a m % m := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨c, hc⟩ := hsP i hi
      have h2 : 2 ≤ s i := (hp i).two_le
      have h3 := Nat.le_of_dvd hP (hsP i hi)
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [hc, show 2 * (s i * c) = s i * (2 * c) by ring, Nat.add_mul_mod_self_left]
      exact hk i hi
    have hc : ((range (B + 1)).image s).card = B + 1 := by rw [card_image_of_injective _ hi, card_range]
    have := card_le_card hsub; omega
