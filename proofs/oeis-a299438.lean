import OMAStatements.S_oeis_a299438

-- Credit: @Squee451.

open OMA.S_oeis_a299438

theorem OMA.solution : type_of% @OMA.S_oeis_a299438.main := by
  classical
  intro n hn
  by_contra h; push Not at h
  let K := 2 ^ (4 * (n + 1) ^ 2)
  let L := 4 * (n + 1) ^ 2 + n
  have ht (j : Fin K) : ∃ e : Fin n → Fin (L + 1), ∏ i : Fin n, (i.1 + 1) ^ (e i).1 = j.1 + 1 + ∑ i : Fin n, i.1 * (e i).1 := by
    obtain ⟨v, hv, hp⟩ := h (j.1 + 1) (by omega)
    let w : Fin (j.1 + 1) → Fin n := fun m => ⟨v m - 1, by have := hv m; omega⟩
    let ex (i : Fin n) := if i.1 = 0 then 0 else (Finset.univ.filter fun m => w m = i).card
    have hw m : (w m).1 + 1 = v m := Nat.sub_add_cancel (hv m).1
    have hpe : ∏ i : Fin n, (i.1 + 1) ^ ex i = ∏ m, ((w m).1 + 1) := by
      calc _ = ∏ i : Fin n, (i.1 + 1) ^ (Finset.univ.filter fun m => w m = i).card :=
            Finset.prod_congr rfl fun i _ => by by_cases hi : i.1 = 0 <;> simp [ex, hi]
        _ = _ := by simpa using Finset.prod_fiberwise' Finset.univ w (fun i : Fin n => i.1 + 1)
    have hse : ∑ i : Fin n, i.1 * ex i = ∑ m, (w m).1 := by
      calc _ = ∑ i : Fin n, i.1 * (Finset.univ.filter fun m => w m = i).card :=
            Finset.sum_congr rfl fun i _ => by by_cases hi : i.1 = 0 <;> simp [ex, hi]
        _ = _ := by simpa [Nat.mul_comm] using Finset.sum_fiberwise' Finset.univ w (fun i : Fin n => i.1)
    have hprod : ∏ i : Fin n, (i.1 + 1) ^ ex i ≤ 2 ^ L := by
      rw [hpe]
      calc ∏ m, ((w m).1 + 1) = ∑ m, v m := by simpa only [hw] using hp
        _ ≤ ∑ _ : Fin (j.1 + 1), n := Finset.sum_le_sum fun m _ => (hv m).2
        _ = n * (j.1 + 1) := by simp [Nat.mul_comm]
        _ ≤ n * K := Nat.mul_le_mul_left n (by omega)
        _ ≤ 2 ^ n * K := Nat.mul_le_mul_right K Nat.lt_two_pow_self.le
        _ = 2 ^ L := by simp [K, L, pow_add, Nat.mul_comm]
    have heb i : ex i ≤ L := by
      by_cases hi : i.1 = 0
      · simp [ex, hi]
      · exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 <|
          calc 2 ^ ex i ≤ (i.1 + 1) ^ ex i := Nat.pow_le_pow_left (by omega) _
            _ ≤ ∏ r : Fin n, (r.1 + 1) ^ ex r := Finset.single_le_prod' (f := fun r : Fin n => (r.1 + 1) ^ ex r)
              (fun r _ => one_le_pow₀ (Nat.succ_pos r.1)) (Finset.mem_univ i)
            _ ≤ 2 ^ L := hprod
    refine ⟨fun i => ⟨ex i, Nat.lt_succ_of_le (heb i)⟩, ?_⟩
    rw [hpe, hse]; calc ∏ m, ((w m).1 + 1) = ∑ m, ((w m).1 + 1) := by simpa only [hw] using hp
      _ = j.1 + 1 + ∑ m, (w m).1 := by simp [Finset.sum_add_distrib, Nat.add_comm]
  choose e he using ht
  have hcard : K ≤ (L + 1) ^ n := by
    simpa using Fintype.card_le_of_injective e fun a b hab => Fin.ext <| by have ha := he a; have hb := he b; rw [hab] at ha; omega
  have hbase : L + 1 ≤ 2 ^ (4 * (n + 1)) := by
    have hn2 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    calc L + 1 ≤ 8 * (n + 1) ^ 2 := by dsimp [L]; nlinarith
      _ ≤ 8 * (2 ^ n) ^ 2 := by gcongr
      _ = 2 ^ (2 * n + 3) := by rw [Nat.mul_comm 2 n, pow_add, pow_mul]; ring
      _ ≤ 2 ^ (4 * (n + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt : (L + 1) ^ n < K := calc (L + 1) ^ n ≤ (2 ^ (4 * (n + 1))) ^ n := Nat.pow_le_pow_left hbase n
    _ = 2 ^ (4 * (n + 1) * n) := (pow_mul _ _ _).symm
    _ < K := Nat.pow_lt_pow_right (by decide) (by nlinarith)
  omega
