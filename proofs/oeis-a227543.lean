import OMAStatements.S_oeis_a227543

open PowerSeries

-- Problem: oeis-a227543, Kurkov's table for the coefficients of a Stieltjes continued fraction
-- Upstream: formal-conjectures statements/oeis-a227543.lean:0 (declaration OMA.S_oeis_a227543.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Status of the mathematics: the OEIS entry lists the statement as a conjecture of M. Kurkov
-- (2024). Mathematically it is the classical reading of a Stieltjes continued fraction as a sum
-- over weighted Dyck paths (Flajolet, Combinatorial aspects of continued fractions, 1980), with
-- the table P counting weighted ballot paths; so this is a formalization of a result that
-- follows from known theory, and no new result is claimed. I did not find this exact recursive
-- formulation proved in print (quick check only).
--
-- Proof idea. Let W h be the product of the tails B 0, ..., B (h-1). The functional equation
-- B h = 1 + f(h) x B h B (h+1) gives W (h+1) = W h + f(h) x W (h+2), which read coefficientwise
-- is the recursion of the table. Hence P f n k = [x^k] W (n-k+1) for k <= n (lemma key, by
-- induction on n and then on k), and k = n gives the claim.

open OMA.S_oeis_a227543 in
theorem OMA.solution : type_of% @OMA.S_oeis_a227543.main := by
  intro R _ f B hB n
  let W (h : ℕ) := ∏ i ∈ Finset.range h, B i
  have hW0 (h : ℕ) : coeff 0 (W h) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_prod]
    exact Finset.prod_eq_one fun i _ => by simpa using congrArg constantCoeff (hB i)
  have hkey : ∀ m k, k ≤ m → P f m k = coeff k (W (m - k + 1)) := by
    intro m
    induction m with
    | zero =>
      intro k hk
      obtain rfl : k = 0 := by omega
      simp [P, hW0]
    | succ m ihm =>
      intro k
      induction k with
      | zero => intro _; simp [P, hW0]
      | succ k ihk =>
        intro hk
        have h1 : P f (m + 1) k = coeff k (W (m - k + 2)) := by
          simpa only [show m + 1 - k + 1 = m - k + 2 by omega] using ihk (by omega)
        have h2 : P f m (k + 1) = coeff (k + 1) (W (m - k)) := by
          by_cases hlt : k < m
          · simpa only [show m - (k + 1) + 1 = m - k by omega] using ihm (k + 1) (by omega)
          · obtain rfl : k = m := by omega
            have h0 : P f k (k + 1) = 0 := by cases k <;> simp [P]
            simp [h0, W, coeff_one]
        have hrec : W (m - k + 1) = W (m - k) + C (f (m - k)) * (X * W (m - k + 2)) := by
          simp only [W, Finset.prod_range_succ]
          linear_combination (∏ i ∈ Finset.range (m - k), B i) * hB (m - k)
        rw [P, if_neg (by omega), h1, h2, show m + 1 - (k + 1) + 1 = m - k + 1 by omega,
          hrec, map_add, coeff_C_mul, coeff_succ_X_mul]
  simpa [W] using (hkey n n le_rfl).symm
