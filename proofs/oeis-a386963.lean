import OMAStatements.S_oeis_a386963
import Mathlib.NumberTheory.Chebyshev
-- Credit: @oh-meh

open OMA.S_oeis_a386963 Filter Topology Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a386963.main := by
  classical
  let P (m : ℕ) := Odd m ∧ ¬ m.Prime
  have prog (j : ℕ) : P (6 * j + 9) := ⟨⟨3 * j + 4, by omega⟩, fun h => by
    rcases (Nat.dvd_prime h).mp (⟨2 * j + 3, by omega⟩ : 3 ∣ 6 * j + 9) with h | h <;> omega⟩
  have infP : (Set.ofPred P).Infinite :=
    (Set.infinite_range_of_injective (f := fun j => 6 * j + 9) fun i j h => by dsimp at h; omega).mono
      (by rintro _ ⟨j, rfl⟩; exact prog j)
  have gap (i : ℕ) (hp : ¬ (oddValue i + 2).Prime) : a i = 2 := by
    have hi : P (oddValue i) := Nat.nth_mem_of_infinite infP i
    have hj : P (oddValue (i + 1)) := Nat.nth_mem_of_infinite infP (i + 1)
    have hlt : oddValue i < oddValue (i + 1) := Nat.nth_strictMono infP (Nat.lt_succ_self i)
    obtain ⟨k, hk⟩ := hi.1; obtain ⟨l, hl⟩ := hj.1
    have hu : oddValue (i + 1) ≤ oddValue i + 2 := by
      by_contra! h; have : oddValue i + 2 ≤ oddValue i := Nat.le_nth_of_lt_nth_succ (p := P) h ⟨⟨k + 1, by omega⟩, hp⟩; omega
    have heq : oddValue (i + 1) = oddValue i + 2 := by omega
    have h0 : isA065090 (oddValue i) := ⟨by omega, .inr hi.2⟩
    have h1 : isA065090 (oddValue i + 1) := ⟨by omega, .inl ⟨k + 1, by omega⟩⟩
    unfold a pos
    rw [heq, Nat.count_succ_eq_succ_count h1, Nat.count_succ_eq_succ_count h0]; omega
  have bad_le (N : ℕ) : ((range N).filter fun i => a i ≠ 2).card ≤ (6 * N + 11).primeCounting := by
    have sub : ((range N).filter fun i => a i ≠ 2).image (fun i => oddValue i + 2) ⊆ (6 * N + 11).primesLE := by
      intro x hx; obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; obtain ⟨hlt, hbad⟩ := mem_filter.mp hi
      have hle : oddValue i ≤ 6 * i + 9 := Nat.nth_le_of_strictMonoOn_of_mapsTo (p := P) (fun j => 6 * j + 9)
        (fun j _ => prog j) fun a _ b _ h => by dsimp; omega
      exact Nat.mem_primesLE.mpr ⟨by have := mem_range.mp hlt; omega, by_contra fun hp => hbad (gap i hp)⟩
    have hinj : Function.Injective (fun i => oddValue i + 2) := fun i j h => Nat.nth_injective infP (Nat.add_right_cancel h)
    have hc := card_le_card sub
    rw [card_image_of_injective _ hinj, Nat.primesLE_card_eq_primeCounting] at hc; exact hc
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let X (N : ℕ) : ℝ := ((6 * N + 11 : ℕ) : ℝ)
  have hx : Tendsto X atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨b, fun n hn => by omega⟩)
  let C := Real.log 4 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  filter_upwards [eventually_ge_atTop (1 : ℕ), hx.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1)),
    (Real.tendsto_log_atTop.comp hx).eventually_gt_atTop (17 * C / ε)] with N hN hπ hlog
  change 17 * C / ε < Real.log (X N) at hlog
  have hX : X N ≤ 17 * N := by
    dsimp [X]; push_cast
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < Real.log (X N) := lt_trans (by positivity) hlog
  have hπ' : ((6 * N + 11).primeCounting : ℝ) ≤ C * X N / Real.log (X N) := by
    change ((Nat.floor (↑(6 * N + 11) : ℝ)).primeCounting : ℝ) ≤ _ at hπ
    rw [Nat.floor_natCast] at hπ; exact hπ
  have hbad := bad_le N
  have hsum := card_filter_add_card_filter_not (s := range N) (fun i => a i = 2); rw [card_range] at hsum
  change ((range N).filter fun i => a i = 2).card + ((range N).filter fun i => a i ≠ 2).card = N at hsum
  let good := ((range N).filter fun i => a i = 2).card
  have h1 : (good : ℝ) ≤ N := by exact_mod_cast (show good ≤ N by dsimp [good]; omega)
  have h2 : (N : ℝ) - good ≤ (6 * N + 11).primeCounting :=
    sub_le_iff_le_add.mpr (by exact_mod_cast (show N ≤ (6 * N + 11).primeCounting + good by dsimp [good]; omega))
  change dist ((good : ℝ) / N) 1 < ε
  rw [Real.dist_eq, abs_of_nonpos (by rw [sub_nonpos, div_le_iff₀ hNp]; simpa using h1)]
  have hbd : C * X N / Real.log (X N) < ε * N := (div_lt_iff₀ hL).mpr <|
    (mul_le_mul_of_nonneg_left hX hC.le).trans_lt (by have := mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hlog) hNp; linarith)
  have := h2.trans_lt (hπ'.trans_lt hbd); rw [neg_sub, sub_lt_comm, lt_div_iff₀ hNp]; linarith
