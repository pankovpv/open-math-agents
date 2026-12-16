import OMAStatements.S_oeis_a366412

open OMA.S_oeis_a366412

private def ca (b e : ℕ) : ℕ := (b * b * 7529536 / e - b) / 13
private def cc (b e : ℕ) : ℕ := (b * 7529536 - e) / 13
private def qb (b e : ℕ) : Bool :=
  let a := ca b e; let c := cc b e
  !(decide (537824 ≤ a ∧ a < 7529536 ∧ c < 7529536 ∧ (a * 14 + b) * c = a * (b * 7529536 + c))) ||
  decide ((a = b * 579195 ∧ c = b * 579195) ∨
    (a = a / 14 * 14 + b ∧ b * 537824 ≤ c ∧ 38416 ≤ a / 14 ∧ a / 14 < 537824 ∧ c - b * 537824 < 537824 ∧
      (a / 14 * 14 + b) * (c - b * 537824) = a / 14 * (b * 537824 + (c - b * 537824))))

private lemma qb_all : (List.range 14).all (fun b => (List.range 182).all (qb b)) = true := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a366412.main) := fun h => h 14 (by norm_num) (by norm_num) 6 (by norm_num)
  (by
    rintro ⟨a, b, c, ⟨ha1, ha2, hb2, hc, heq⟩, ⟨_, _, hbc, hall⟩, hext⟩
    norm_num at ha1 ha2 hb2 hc heq
    have hb : 1 ≤ b := by rcases Nat.eq_zero_or_pos b with rfl | h0; exact absurd ⟨rfl, by nlinarith⟩ hbc; exact h0
    have h1 : c * (13 * a + b) = a * b * 7529536 := by nlinarith
    have hc0 : 1 ≤ c := by rcases Nat.eq_zero_or_pos c with rfl | h0; nlinarith; exact h0
    have h2 : 13 * c < b * 7529536 := by nlinarith
    obtain ⟨e, he⟩ : ∃ e, b * 7529536 = 13 * c + e := ⟨b * 7529536 - 13 * c, by omega⟩
    have h3 : (13 * a + b) * e = b * b * 7529536 := by
      have : ((13 * a + b) * e : ℤ) = b * b * 7529536 := by
        have h1' : ((c : ℤ) * (13 * a + b)) = a * b * 7529536 := by exact_mod_cast h1
        have he' : ((b : ℤ) * 7529536) = 13 * c + e := by exact_mod_cast he
        linear_combination (-(13 * (a : ℤ) + b)) * he' - 13 * h1'
      exact_mod_cast this
    have hbb : b * b ≤ 169 := by nlinarith
    have h4 : e * 6991713 ≤ 1272491584 := by nlinarith
    have he0 : 0 < e := by rcases Nat.eq_zero_or_pos e with rfl | h0; nlinarith; exact h0
    have h5 : b * b * 7529536 / e = 13 * a + b := Nat.div_eq_of_eq_mul_left he0 h3.symm
    obtain rfl : c = cc b e := by unfold cc; omega
    obtain rfl : a = ca b e := by unfold ca; rw [h5]; omega
    have hq : qb b e = true := (List.all_eq_true.mp ((List.all_eq_true.mp qb_all) b (List.mem_range.mpr hb2))) e (List.mem_range.mpr (by omega))
    simp only [qb, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hq
    rcases hq with hq | hq | ⟨q1, q2, q3, q4, q5, q6⟩
    · exact hq ⟨ha1, ha2, hc, heq⟩
    · have r6 : repunit 14 6 = 579195 := by decide
      exact hall ⟨by rw [r6]; exact hq.1, by rw [r6]; exact hq.2⟩
    · exact hext ⟨_, _, by norm_num, ⟨by norm_num; exact q3, by norm_num; exact q4, hb2, by norm_num; exact q5, by norm_num; exact q6⟩, q1, by norm_num; omega⟩)
  ⟨7665284, 11, 89196032, by unfold IsSol; norm_num,
    ⟨by norm_num, by norm_num, by norm_num, by unfold AllDigitsEqual; rw [show repunit 14 7 = 8108731 by decide]; norm_num⟩,
    fun ⟨_, _, _, _, _, _⟩ => by omega⟩
