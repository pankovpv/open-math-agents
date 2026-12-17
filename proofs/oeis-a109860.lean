import OMAStatements.S_oeis_a109860

-- Franklin T. Adams-Watters disproved the conjecture; first Lean disproof #48928.
open OMA.S_oeis_a109860

private noncomputable abbrev L (n : ℕ) := T n (n - 1)
private abbrev E (n m : ℕ) := L n < m ∧ m.Coprime (n + 1).factorial

private lemma many (n : ℕ) : {m | E n m}.Infinite := Set.infinite_of_forall_exists_gt fun b =>
  have := Nat.factorial_pos (n + 1)
  ⟨(L n + b + 1) * (n + 1).factorial + 1, ⟨by nlinarith, by simp [Nat.Coprime]⟩, by nlinarith⟩

private lemma blks (n : ℕ) (hn : 2 ≤ n) : n + L n / 3 ≤ L (n + 1) / 3 := by
  let r := T (n + 1)
  have hm (j : ℕ) : E n (r j) := by simpa [r, T] using Nat.nth_mem_of_infinite (many n) j
  have res (j : ℕ) : r j % 6 = 1 ∨ r j % 6 = 5 := by
    have hc := (hm j).2.coprime_dvd_right (Nat.factorial_dvd_factorial (m := 3) (by omega))
    have g : (r j % 6).gcd 6 = 1 := (Nat.gcd_rec 6 (r j)).symm.trans hc.symm
    have := Nat.mod_lt (r j) (by decide : 0 < 6)
    interval_cases r j % 6 <;> simp_all
  have ord : StrictMono (fun j => r j / 3) := fun i j hij => by
    have hlt : r i < r j := by simpa [r, T] using Nat.nth_strictMono (many n) hij
    have := res i; have := res j; dsimp; omega
  have h1 := ord.add_le_nat n 0; have := (hm 0).1
  change n + r 0 / 3 ≤ r n / 3 at h1; change n + L n / 3 ≤ r n / 3; omega

private lemma gr (k : ℕ) : k * (k + 3) ≤ 2 * (L (k + 2) / 3) := by
  induction k with
  | zero => simp
  | succ k ih => have := blks (k + 2) (by omega); nlinarith

private lemma cap {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n < p) (hit : p ^ 2 ≤ L n) : IsTerm (p ^ 2) := by
  classical
  induction n with
  | zero => simp [L, T, hp.ne_zero] at hit
  | succ n ih =>
    by_cases prev : p ^ 2 ≤ L n
    · exact ih (by omega) prev
    have gd : E n (p ^ 2) := ⟨by omega, Nat.Coprime.pow_left _ (by rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]; omega)⟩
    have bd : p ^ 2 ≤ Nat.nth (E n) n := by simpa [L, T] using hit
    exact ⟨n + 1, Nat.count (E n) (p ^ 2), by omega, Nat.lt_succ_of_le (Nat.le_nth_of_count_le bd),
      by simpa [T] using Nat.nth_count gd⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a109860.main) := Set.infinite_of_forall_exists_gt fun b => by
  obtain ⟨p, hl, hp⟩ := Nat.exists_infinite_primes (b + 13)
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
  have := gr k; have := Nat.div_mul_le_self (L (k + 2)) 3
  exact ⟨(k + 3) ^ 2, ⟨cap hp (k + 2) (by omega) (by nlinarith), by nlinarith,
    Nat.Prime.not_prime_pow (by decide)⟩, by nlinarith⟩
