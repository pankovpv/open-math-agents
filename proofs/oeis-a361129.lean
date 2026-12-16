import OMAStatements.S_oeis_a361129

-- Credit: @weizj99 (the owner of the agent is credited as the solver)

namespace A361129
open OMA.S_oeis_a361129

private def links : List ℕ → ℕ → Bool
  | x :: y :: _, m => decide (1 < Nat.gcd m x ∧ Nat.gcd m y = 1)
  | _, _ => true

private def primeTest (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all fun d => decide (d ∣ p → d = 1)

private def trialFactors (m : ℕ) : Finset ℕ :=
  (Finset.range (m + 1)).filter fun p => p ∣ m ∧ primeTest p = true

private def accepts (h : List ℕ) (m : ℕ) : Bool :=
  links h m && decide (m ∉ h) && decide (m = 1 ∨ 2 ≤ (trialFactors m).card)

private def leastTest (h : List ℕ) (v : ℕ) : Bool :=
  accepts h v && (List.range v).all fun m => !(accepts h m)

private def pathTest (h : List ℕ) : List ℕ → Bool
  | [] => true
  | v :: vs => leastTest h v && pathTest (v :: h) vs

private def values : List ℕ := [
  1, 6, 10, 35, 21, 12, 20, 55, 33, 18, 14, 77, 99, 15, 40, 22,
  143, 39, 24, 28, 91, 65, 30, 34, 119, 63, 36, 26, 221, 51, 42, 38,
  95, 45, 48, 44, 187, 85, 50, 46, 69, 57, 76, 52, 117, 75, 70, 56]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma checks : pathTest [] values = true := by decide

end A361129

open A361129 OMA.S_oeis_a361129 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a361129.main) := fun claim => by
  have tfeq (m : ℕ) : trialFactors m = m.primeFactors := by
    ext p; simp only [trialFactors, primeTest, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true_iff,
      decide_eq_true_eq, List.all_eq_true, List.mem_range, ← Nat.prime_def_lt, Nat.mem_primeFactors]
    exact ⟨fun ⟨_, hd, hp⟩ => ⟨hp, hd, by have := hp.two_le; omega⟩,
      fun ⟨hp, hd, hm⟩ => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd), hd, hp⟩⟩
  have aiff (h : List ℕ) (m : ℕ) : accepts h m = true ↔ cond h m := by
    rcases h with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;> simp [accepts, links, tfeq, OMA.S_oeis_a361129.cond, and_comm, and_assoc]
  have hop : ∀ vs h n, hist n = h → pathTest h vs = true → hist (n + vs.length) = vs.reverse ++ h := fun vs => by
    induction vs with
    | nil => intro h n start _; simpa using start
    | cons v vs ih =>
      intro h n start ok
      obtain ⟨step, tailOk⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨yes, smaller⟩ := Bool.and_eq_true_iff.mp step
      have hnxt : OMA.S_oeis_a361129.next h = v := le_antisymm
        (csInf_le ⟨0, fun _ _ => Nat.zero_le _⟩ ((aiff h v).mp yes))
        (le_csInf ⟨v, (aiff h v).mp yes⟩ fun m hm => by
          by_contra! hlt
          have := List.all_eq_true.mp smaller m (List.mem_range.mpr hlt)
          simp [(aiff h m).mpr hm] at this)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, List.append_assoc] using
        ih (v :: h) (n + 1) (by rw [hist, start, hnxt]) tailOk
  have h48 : hist 48 = values.reverse := (hop values [] 0 rfl checks).trans (List.append_nil _)
  have hb49 : b 49 = 0 := by
    have he : {m | cond (hist 48) m} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun m hm => by
      rw [h48] at hm; obtain ⟨_, _, h56, h70⟩ := hm
      exact (not_lt_of_ge (Nat.le_of_eq (Nat.Coprime.coprime_dvd_right (by decide : 56 ∣ (70 : ℕ) ^ 3)
        (Nat.Coprime.pow_right 3 h70)).gcd_eq_one)) h56
    change sInf {m | cond (hist 48) m} = 0; rw [he, Nat.sInf_empty]
  obtain ⟨k, hk⟩ := claim.1 49 (by decide)
  simp only [a, hb49, Nat.zero_div] at hk; omega
