import OMAStatements.S_oeis_a274010
import Mathlib

open OMA.S_oeis_a274010 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a274010.main := fun n hn => by
  have cond (t : ℕ) (ht : 1 ≤ t) : t ∣ n * t / (t + 1) ↔ n % (t + 1) = 0 ∨ n % (t + 1) = 1 := by
    obtain ⟨q, r, hr, hq⟩ : ∃ q r, r < t + 1 ∧ n = (t + 1) * q + r := ⟨n / (t + 1), n % (t + 1), Nat.mod_lt _ (by omega), (Nat.div_add_mod n (t + 1)).symm⟩
    rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    rcases r with _ | r'
    · rw [add_zero, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]; simp
    · obtain ⟨u, rfl⟩ : ∃ u, t = r' + u := ⟨t - r', by omega⟩
      rw [show ((r' + u + 1) * q + (r' + 1)) * (r' + u) = u + (r' + u + 1) * (q * (r' + u) + r') by ring,
        Nat.add_mul_div_left _ _ (by omega : 0 < r' + u + 1), Nat.div_eq_of_lt (by omega), zero_add]
      exact ⟨fun h => Or.inr (by have := Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_right (Dvd.intro_left q rfl)).mp h) (by omega); omega),
        fun h => by rcases h with h | h; omega; rw [show r' = 0 by omega]; simp⟩
  have h1n : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  have h1n' : 1 ∈ (n - 1).divisors := Nat.one_mem_divisors.mpr (by omega)
  have hset : (Icc 2 n).filter (fun m => (m - 1) ∣ n * (m - 1) / m) = n.divisors.erase 1 ∪ (n - 1).divisors.erase 1 := by
    ext m; simp only [mem_filter, mem_Icc, mem_union, mem_erase, Nat.mem_divisors]
    refine ⟨fun ⟨⟨h2, _⟩, hc⟩ => ?_, fun h => ?_⟩
    · obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel, cond t (by omega)] at hc
      rcases hc with hc | hc
      · exact Or.inl ⟨by omega, Nat.dvd_of_mod_eq_zero hc, by omega⟩
      · exact Or.inr ⟨by omega, ⟨n / (t + 1), by have := Nat.div_add_mod n (t + 1); omega⟩, by omega⟩
    · rcases h with ⟨hm1, hd, -⟩ | ⟨hm1, hd, -⟩
      · have hm0 : m ≠ 0 := fun h => by rw [h, Nat.zero_dvd] at hd; omega
        have hle := Nat.le_of_dvd (by omega) hd
        obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
        exact ⟨⟨by omega, hle⟩, by rw [Nat.add_sub_cancel, cond t (by omega)]; exact Or.inl (Nat.mod_eq_zero_of_dvd hd)⟩
      · have hm0 : m ≠ 0 := fun h => by rw [h, Nat.zero_dvd] at hd; omega
        have hle := Nat.le_of_dvd (by omega) hd
        obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
        obtain ⟨c, hc⟩ := hd
        exact ⟨⟨by omega, by omega⟩, by rw [Nat.add_sub_cancel, cond t (by omega)]; right; rw [show n = (t + 1) * c + 1 by omega, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)⟩
  have hdisj : Disjoint (n.divisors.erase 1) ((n - 1).divisors.erase 1) := disjoint_left.mpr fun m h1 h2 => by
    simp only [mem_erase, Nat.mem_divisors] at h1 h2
    exact h1.1 (Nat.dvd_one.mp ((Nat.dvd_add_right h2.2.1).mp (by rw [Nat.sub_add_cancel (by omega)]; exact h1.2.1)))
  unfold a; rw [hset, card_union_of_disjoint hdisj, card_erase_of_mem h1n, card_erase_of_mem h1n']
  have p1 : 1 ≤ n.divisors.card := card_pos.mpr ⟨1, h1n⟩
  have p2 : 1 ≤ (n - 1).divisors.card := card_pos.mpr ⟨1, h1n'⟩
  push_cast [Nat.cast_sub p1, Nat.cast_sub p2]; ring
