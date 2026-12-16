import OMAStatements.S_oeis_a232559

open OMA.S_oeis_a232559 Nat

private abbrev row (k : ℕ) := level k false []
private abbrev fw (n : ℕ) := (digits348366 n).reverse.map Bool.not

private lemma splitR (k : ℕ) : row (k + 2) = (row k).map (true :: ·) ++ (row (k + 1)).map (false :: ·) := by
  have pref : ∀ k s u v, level k s (u ++ v) = (level k s v).map (u ++ ·) := fun k => by
    induction k with
    | zero => rintro (_ | _) u v <;> simp [level, List.append_assoc]
    | succ k ih => rintro (_ | _) u v; exact ih true u v; simp only [level, List.append_assoc, List.map_append]; rw [ih false, ih true]
  change level k false ([true] ++ []) ++ level k true ([false] ++ []) = _
  rw [pref k false [true] [], pref k true [false] []]; rfl

private lemma rsz : ∀ k, (row k).length = fib (k + 1)
  | 0 | 1 => rfl
  | k + 2 => by rw [splitR, List.length_append, List.length_map, List.length_map, rsz k, rsz (k + 1)]; exact fib_add_two.symm

private lemma ent : ∀ k i, i < fib (k + 1) → (row k)[i]? = some (fw (fib (k + 2) + i))
  | 0, i, hi => by
    have : i = 0 := by simpa using hi
    subst i; change some [] = some ((digits348366 1).reverse.map Bool.not); rw [digits348366.eq_def]; simp
  | 1, i, hi => by
    have : i = 0 := by simpa using hi
    subst i; change some [false] = some (fw 2); unfold fw; rw [digits348366.eq_def 2]
    have h1 : fib (generation 2) = 1 := by decide
    have h2 : generation 2 = 2 := by decide
    have h3 : generation 1 = 1 := by decide
    simp [h1, h2, h3]; rw [digits348366.eq_def 1]; simp
  | k + 2, i, hi => by
    have genAt (m j : ℕ) (hj : j < fib (m + 1)) : generation (fib (m + 2) + j) = m + 1 := by
      have := le_greatestFib.mpr (show fib (m + 2) ≤ fib (m + 2) + j by omega)
      have := greatestFib_lt.mpr (show fib (m + 2) + j < fib (m + 3) by rw [show fib (m + 3) = fib (m + 1) + fib (m + 2) from fib_add_two]; omega)
      unfold generation; omega
    have step (n p : ℕ) (hn : 1 < n) (hp : p < n) (eqp : n - fib (generation n) = p) :
        fw n = (!(decide ((generation n - generation p) % 2 = 1))) :: fw p := by
      unfold fw; rw [digits348366.eq_def n]; simp [show ¬ n ≤ 1 by omega, eqp, hp]
    have h3 : fib (k + 3) = fib (k + 1) + fib (k + 2) := fib_add_two
    have h4 : fib (k + 4) = fib (k + 2) + fib (k + 3) := fib_add_two
    have pos1 : 0 < fib (k + 1) := fib_pos.mpr (by omega)
    have pos2 : 0 < fib (k + 2) := fib_pos.mpr (by omega)
    have cur := genAt (k + 2) i hi; change generation (fib (k + 4) + i) = k + 3 at cur; change i < fib (k + 3) at hi
    rw [splitR]
    by_cases left : i < fib (k + 1)
    · have prev := genAt k i left
      have e := step (fib (k + 4) + i) (fib (k + 2) + i) (by omega) (by omega) (by rw [cur]; omega)
      rw [List.getElem?_append_left (by simpa [rsz] using left), List.getElem?_map, ent k i left, e]; simp [cur, prev]
    · let j := i - fib (k + 1); have hj : j < fib (k + 2) := by dsimp [j]; omega
      have prev := genAt (k + 1) j hj; change generation (fib (k + 3) + j) = k + 2 at prev
      have e := step (fib (k + 4) + i) (fib (k + 3) + j) (by omega) (by dsimp [j]; omega) (by rw [cur]; dsimp [j]; omega)
      rw [List.getElem?_append_right (by simp [rsz]; omega), List.length_map, rsz, List.getElem?_map, ent (k + 1) j hj, e]; simp [cur, prev]

theorem OMA.solution : type_of% @OMA.S_oeis_a232559.main := fun n hn => by
  have h : 2 ≤ greatestFib n := le_greatestFib.mpr (by change 1 ≤ n; omega)
  let k := greatestFib n - 2
  have eqk : greatestFib n = k + 2 := by dsimp [k]; omega
  have hg : generation n = k + 1 := by unfold generation; omega
  have lo := fib_greatestFib_le n; have hi := lt_fib_greatestFib_add_one n
  rw [eqk] at lo hi; rw [show fib (k + 2 + 1) = fib (k + 1) + fib (k + 2) from fib_add_two] at hi
  have he := ent k (n - fib (k + 2)) (by omega)
  rw [show fib (k + 2) + (n - fib (k + 2)) = n by omega] at he; simpa [hg] using he
