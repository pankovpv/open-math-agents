import OMAStatements.S_oeis_a261870

open OMA.S_oeis_a261870 Relation

private def path (x : ℕ) : List ℕ → Prop
  | [] => x = 1
  | y :: ys => mixed x y ∧ path y ys

private lemma psound {x : ℕ} {xs : List ℕ} (h : path x xs) : ReflTransGen mixed x 1 := by
  induction xs generalizing x with
  | nil => change x = 1 at h; subst x; exact .refl
  | cons y ys ih => exact .head h.1 (ih h.2)

private lemma smono : Monotone seen := monotone_nat_of_le_succ fun _ => Finset.subset_insert _ _
private lemma sterm (i : ℕ) : a109732 i ∈ seen i := by cases i with | zero => simp [a109732, seen] | succ _ => exact Finset.mem_insert_self _ _

private lemma nspec (i : ℕ) : a109732 (i + 1) ∈ available (seen i) := by
  apply Nat.sInf_mem
  have hn : (seen i).Nonempty := ⟨_, sterm i⟩
  let m := (seen i).max' hn
  refine ⟨2 * m + 1, fun h => by have : 2 * m + 1 ≤ m := Finset.le_max' (seen i) _ h; omega, m, Finset.max'_mem _ _, Or.inl rfl⟩

private lemma tinj : Function.Injective a109732 := by
  have sep {i j : ℕ} (h : i < j) : a109732 i ≠ a109732 j := fun e => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact (nspec k).1 (e ▸ smono (by omega : i ≤ k) (sterm i))
  intro i j e
  rcases lt_trichotomy i j with h | h | h
  · exact (sep h e).elim
  · exact h
  · exact (sep h e.symm).elim

theorem OMA.solution : type_of% @OMA.S_oeis_a261870.main := by
  constructor
  · intro hc x hx
    obtain ⟨y, h, hy⟩ := hc x hx
    have reach : ReflTransGen mixed x y := by
      clear hy; induction h with
      | refl => exact .refl
      | tail _ hs ih =>
        apply ih.tail; change _ = usual _ at hs; rw [hs]; unfold usual
        split_ifs with he
        · right; omega
        · exact Or.inl rfl
    apply reach.trans
    rcases hy with rfl | rfl | rfl
    · exact .refl
    · exact psound (xs := [14,7,20,10,29,86,43,128,64,32,16,8,4,2,1]) (by norm_num [path, mixed])
    · exact psound (xs := [50,25,74,37,110,55,164,82,41,122,61,182,91,272,136,68,203,608,304,152,76,38,19,56,28,14,7,20,10,29,86,43,128,64,32,16,8,4,2,1]) (by norm_num [path, mixed])
  · intro hw
    have cseen {x y i : ℕ} (hx : x ∈ seen i) (hxy : entails x y) : ∃ k, y ∈ seen k := by
      by_contra! h
      have bd (j : ℕ) : a109732 (i + j + 1) ≤ y := Nat.sInf_le (s := available (seen (i + j))) ⟨h _, x, smono (by omega) hx, hxy⟩
      apply not_injective_infinite_finite (fun j => (⟨a109732 (i + j + 1), Nat.lt_succ_of_le (bd j)⟩ : Fin (y + 1)))
      intro a b he; have := tinj (show a109732 (i + a + 1) = a109732 (i + b + 1) from congrArg Fin.val he); omega
    have oddS : ∀ i, ∀ x ∈ seen i, Odd x := by
      intro i; induction i with
      | zero => intro x hx; have : x = 1 := Finset.mem_singleton.mp hx; subst x; decide
      | succ i ih =>
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | ho
        · obtain ⟨y, hy, hrel⟩ := (nspec i).2; obtain ⟨k, hk⟩ := ih y hy
          rcases hrel with h | h
          · exact ⟨y, h⟩
          · change Odd (a109732 (i + 1)); rw [Nat.odd_iff]; omega
        · exact ih x ho
    have siff : ∀ i x, x ∈ seen i → ∃ j ≤ i, a109732 j = x := by
      intro i; induction i with
      | zero => intro x h; exact ⟨0, le_rfl, (Finset.mem_singleton.mp h).symm⟩
      | succ i ih =>
        intro x h; rcases Finset.mem_insert.mp h with rfl | ho
        · exact ⟨i + 1, le_rfl, rfl⟩
        · obtain ⟨j, hj, he⟩ := ih x ho; exact ⟨j, by omega, he⟩
    refine ⟨tinj, Set.ext fun y => ⟨fun ⟨i, hi⟩ => hi ▸ oddS i _ (sterm i), fun ⟨k, hk⟩ => ?_⟩⟩
    have lift {n : ℕ} (hh : ReflTransGen mixed n 1) : 0 < n ∧ ∃ i, 2 * n - 1 ∈ seen i := by
      induction hh using ReflTransGen.head_induction_on with
      | refl => exact ⟨by decide, 0, by decide +revert⟩
      | @head a b hab _ ih =>
        obtain ⟨hb, i, hi⟩ := ih
        rcases hab with h | h
        · exact ⟨by omega, cseen hi (Or.inr (by omega))⟩
        · exact ⟨by omega, cseen hi (Or.inl (by omega))⟩
    obtain ⟨_, i, hi⟩ := lift (hw (k + 1) (by omega))
    obtain ⟨j, _, hj⟩ := siff i _ hi
    exact ⟨j, by omega⟩
