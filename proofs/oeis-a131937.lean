import OMAStatements.S_oeis_a131937

open OMA.S_oeis_a131937

private lemma sgap {a : ℕ → ℕ} (ha : (positiveComplement a).Infinite) (n : ℕ) :
    step a n + 1 < step a (n + 1) := by
  have h0 : 0 < complementTerm a 0 := (Nat.nth_mem_of_infinite ha 0).1
  have hlt : complementTerm a 0 < complementTerm a (n + 1) := Nat.nth_strictMono ha (Nat.zero_lt_succ n)
  simp only [step, Finset.sum_range_succ _ (n + 1)]; omega

private lemma smono {a : ℕ → ℕ} (ha : (positiveComplement a).Infinite) : StrictMono (step a) :=
  strictMono_nat_of_lt_succ fun n => by have := sgap ha n; omega

private lemma sinf {a : ℕ → ℕ} (ha : (positiveComplement a).Infinite) :
    (positiveComplement (step a)).Infinite := by
  have hm := smono ha
  refine (Set.infinite_range_of_injective fun i j (h : step a i + 1 = step a j + 1) =>
    hm.injective (Nat.add_right_cancel h)).mono ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨Nat.zero_lt_succ _, fun ⟨j, hj⟩ => ?_⟩
  change step a j = step a n + 1 at hj
  rcases le_or_gt j n with h | h
  · have := hm.monotone h; omega
  · have : step a (n + 1) ≤ step a j := hm.monotone (Nat.succ_le_of_lt h); have := sgap ha n; omega

private lemma s1 {a : ℕ → ℕ} (ha : (positiveComplement a).Infinite) :
    step a 0 = 1 ↔ 1 ∉ Set.range a := by
  rw [show step a 0 = complementTerm a 0 by simp [step]]
  have hm : complementTerm a 0 ∈ positiveComplement a := Nat.nth_mem_of_infinite ha 0
  refine ⟨fun h => (h ▸ hm).2, fun h => ?_⟩
  have hle : complementTerm a 0 ≤ 1 :=
    (Nat.isLeast_nth_of_infinite ha 0).2 ⟨⟨by decide, h⟩, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
  have : 0 < complementTerm a 0 := hm.1; omega

private lemma b1 {seed : ℕ → ℕ} (hs : (positiveComplement seed).Infinite) (k : ℕ) :
    bIter seed k 0 = 1 ↔ 1 ∉ Set.range seed := by
  have h1m {a : ℕ → ℕ} (ha : (positiveComplement a).Infinite) : 1 ∈ Set.range (step a) ↔ 1 ∉ Set.range a := by
    rw [← s1 ha]
    refine ⟨fun ⟨n, hn⟩ => ?_, fun h => ⟨0, h⟩⟩
    have := (smono ha).monotone (Nat.zero_le n)
    have : 0 < step a 0 := by simp [step]; exact (Nat.nth_mem_of_infinite ha 0).1
    omega
  have inv : ∀ k, (positiveComplement (aIter seed k)).Infinite ∧ (1 ∈ Set.range (aIter seed k) ↔ 1 ∈ Set.range seed) := by
    intro k; induction k with
    | zero => exact ⟨hs, Iff.rfl⟩
    | succ k ih =>
      have hn := sinf ih.1
      rw [aIter]
      exact ⟨sinf hn, by rw [h1m hn, h1m ih.1, not_not, ih.2]⟩
  obtain ⟨hinf, hmem⟩ := inv k
  rw [bIter, s1 hinf, hmem]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a131937.main) := by
  rintro ⟨_, b, _, hlim⟩
  have par (p q : ℕ) (hp : p % 2 ≠ q % 2) (hq : 0 < q) : (positiveComplement fun n => 2 * n + p).Infinite :=
    (Set.infinite_range_of_injective fun i j (h : 2 * i + q = 2 * j + q) => by omega).mono <| by
      rintro _ ⟨n, rfl⟩; refine ⟨by change 0 < 2 * n + q; omega, fun ⟨j, (hj : 2 * j + p = 2 * n + q)⟩ => by omega⟩
  have hodd := par 1 2 (by decide) (by decide)
  have heven := par 2 1 (by decide) (by decide)
  obtain ⟨i, hi⟩ := (hlim (fun n => 2 * n + 1) (fun n => by omega) hodd).2 0
  obtain ⟨j, hj⟩ := (hlim (fun n => 2 * n + 2) (fun n => by omega) heven).2 0
  have hf : b 0 = 1 := (hj j le_rfl).symm.trans ((b1 heven j).2 fun ⟨n, (hn : 2 * n + 2 = 1)⟩ => by omega)
  exact ((b1 hodd i).1 ((hi i le_rfl).trans hf)) ⟨0, rfl⟩
