import OMAStatements.S_oeis_a238476

open OMA.S_oeis_a238476

theorem OMA.solution : type_of% @OMA.S_oeis_a238476.main := fun n hn => by
  have eb : ∀ l v, collatz^[l] (2 ^ l * v) = v := fun l => by
    induction l with | zero => intro _; simp | succ l ih => intro v; rw [Function.iterate_succ_apply, pow_succ, show (2 : ℕ) ^ l * 2 * v = 2 * (2 ^ l * v) by ring, collatz]; simp [ih]
  have pm3 : (2 ^ (2 * n - 1) : ℕ) % 3 = 2 := by rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
  have lrel (k : ℕ) : 3 * Mo n k + 1 = (2 ^ (2 * n - 1) : ℤ) * (6 * (k : ℤ) - 1) := by
    have hp : (2 ^ (2 * n - 1) : ℤ) % 3 = 2 := by exact_mod_cast pm3
    have hdiv : 3 * (((2 ^ (2 * n - 1) : ℤ) + 1) / 3) = (2 ^ (2 * n - 1) : ℤ) + 1 := by omega
    unfold Mo; rw [show (2 ^ (2 * n) : ℤ) = 2 ^ (2 * n - 1) * 2 by rw [← pow_succ, show 2 * n - 1 + 1 = 2 * n by omega]]
    linear_combination -hdiv
  have itrace {k m : ℕ} (hk : 1 ≤ k) (h : (m : ℤ) = Mo n k) : Follows n m ∧ (collatz^[2 * n] m : ℤ) = 6 * (k : ℤ) - 1 := by
    let v := 6 * k - 1
    have hv : (v : ℤ) = 6 * (k : ℤ) - 1 := by dsimp [v]; rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
    have he : 3 * m + 1 = 2 ^ (2 * n - 1) * v := by exact_mod_cast (show (3 * (m : ℤ) + 1 : ℤ) = (2 ^ (2 * n - 1) : ℤ) * (v : ℤ) by rw [h, lrel k, hv])
    have hm : m % 2 = 1 := by rw [show 2 ^ (2 * n - 1) = 2 * 2 ^ (2 * n - 2) by rw [show 2 * n - 1 = 2 * n - 2 + 1 by omega, pow_succ, mul_comm], mul_assoc] at he; omega
    have hf (j : ℕ) : collatz^[j + 1] m = collatz^[j] (3 * m + 1) := by rw [Function.iterate_succ_apply, collatz, if_neg (by omega)]
    have hend : collatz^[2 * n] m = v := by rw [show 2 * n = (2 * n - 1) + 1 by omega, hf, he, eb]
    refine ⟨⟨hm, fun j hj => ?_, by rw [hend]; dsimp [v]; omega⟩, by rw [hend, hv]⟩
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    have hh : 3 * m + 1 = 2 ^ (j - 1) * (2 ^ (2 * n - 1 - (j - 1)) * v) := by rw [he, ← mul_assoc, ← pow_add, show j - 1 + (2 * n - 1 - (j - 1)) = 2 * n - 1 by omega]
    rw [show j = j - 1 + 1 by omega, hf, hh, eb, show 2 ^ (2 * n - 1 - (j - 1)) = 2 * 2 ^ (2 * n - 1 - j) by rw [show 2 * n - 1 - (j - 1) = 2 * n - 1 - j + 1 by omega, pow_succ, mul_comm], mul_assoc]; simp
  refine ⟨fun m => ⟨fun ⟨hodd, hpre, hend⟩ => ?_, fun ⟨k, hk, h⟩ => (itrace hk h).1⟩, fun k hk m hm => (itrace hk hm).2⟩
  have tf : ∀ l, (∀ j ∈ Finset.Icc 1 l, collatz^[j] m % 2 = 0) → 3 * m + 1 = 2 ^ l * collatz^[l + 1] m := fun l => by
    induction l with
    | zero => intro _; simp [collatz, show m % 2 ≠ 0 by omega]
    | succ l ih =>
      intro h; have he := h (l + 1) (Finset.mem_Icc.mpr (by omega))
      have hp := ih fun j hj => h j (Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega))
      rw [Function.iterate_succ_apply', collatz, if_pos he, pow_succ, mul_assoc, show 2 * (collatz^[l + 1] m / 2) = collatz^[l + 1] m by omega]; exact hp
  let v := collatz^[2 * n] m
  have he : 3 * m + 1 = 2 ^ (2 * n - 1) * v := by have := tf (2 * n - 1) hpre; rwa [show 2 * n - 1 + 1 = 2 * n by omega] at this
  have hmod := congrArg (· % 3) he; rw [show (3 * m + 1) % 3 = 1 by omega, Nat.mul_mod, pm3] at hmod
  change v % 2 = 1 at hend; let k := v / 6 + 1
  have hz : 3 * (m : ℤ) + 1 = (2 ^ (2 * n - 1) : ℤ) * (v : ℤ) := by exact_mod_cast he
  rw [show (v : ℤ) = 6 * (k : ℤ) - 1 by dsimp [k]; omega, ← lrel k] at hz
  exact ⟨k, by dsimp [k]; omega, by omega⟩
