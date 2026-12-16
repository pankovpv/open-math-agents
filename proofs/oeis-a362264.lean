import OMAStatements.S_oeis_a362264
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Set.Finite.Lattice

open Nat List

namespace A

abbrev Block := Bool × Fin 1000
def f (b : Bool) : ℕ := if b then 9 else 0
def bd (k : ℕ) (p : Block) : List ℕ := digitsAppend 10 3 p.2.val ++ replicate k (f p.1)
def bv (t : ℤ) (p : Block) : ℤ := (p.2.val : ℤ) + if p.1 then t - 1000 else 0
def expn (k : ℕ) (ps : List Block) : List ℕ := ps.flatMap (bd k) ++ [9, 9, 3]
def v (t : ℤ) : List Block → ℤ | [] => 399 | p :: ps => bv t p + t * v t ps

def blk : List Block :=
  [(false,400), (true,960), (true,960), (true,961), (true,962), (true,963), (true,964), (true,965),
   (true,966), (true,967), (true,968), (true,969), (true,970), (true,971), (true,972), (true,973),
   (true,974), (true,975), (true,976), (true,977), (false,818), (true,978), (true,976), (true,975),
   (true,974), (true,973), (true,972), (true,971), (true,970), (true,969), (true,968), (true,967),
   (true,966), (true,965), (true,964), (true,963), (true,962), (true,961), (true,960), (true,959)]

def rt (t : ℤ) : ℤ :=
  20 * (t ^ 20 + 1) - (t + t^2 + t^3 + t^4 + t^5 + t^6 + t^7 + t^8 + t^9 + t^10 +
    t^11 + t^12 + t^13 + t^14 + t^15 + t^16 + t^17 + t^18 + t^19)

lemma bl (k : ℕ) (p : Block) : (bd k p).length = k + 3 := by
  rw [bd, length_append, length_replicate, length_digitsAppend (by decide) 3 p.2.isLt, add_comm]

lemma bve (k : ℕ) (p : Block) : ((ofDigits 10 (bd k p) : ℕ) : ℤ) = bv (10 ^ (k + 3)) p := by
  have nv (m : ℕ) : (ofDigits 10 (replicate m 9) : ℕ) + 1 = 10 ^ m := by
    induction m with | zero => decide | succ m ih => rw [replicate_succ, ofDigits_cons, pow_succ, ← ih]; ring
  rcases p with ⟨b, a⟩
  rw [bd, ofDigits_append, length_digitsAppend (by decide : 1 < 10) 3 a.isLt,
    digitsAppend, ofDigits_append_replicate_zero, ofDigits_digits]
  cases b with
  | false => simp [f, bv]
  | true =>
    have hn : ((ofDigits 10 (replicate k 9) : ℕ) : ℤ) + 1 = (10 : ℤ) ^ k := by exact_mod_cast nv k
    simp only [f, if_true, bv, cast_add, cast_mul, cast_pow, cast_ofNat, pow_add]; linarith

lemma ev (k : ℕ) (ps : List Block) : ((ofDigits 10 (expn k ps) : ℕ) : ℤ) = v (10 ^ (k + 3)) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [show expn k (p :: ps) = bd k p ++ expn k ps by simp [expn], ofDigits_append, cast_add, cast_mul, cast_pow, bl, bve, ih]; rfl

lemma el (k : ℕ) (ps : List Block) : (expn k ps).length = ps.length * (k + 3) + 3 := by
  induction ps with
  | nil => simp [expn]
  | cons p ps ih => rw [show expn k (p :: ps) = bd k p ++ expn k ps by simp [expn], length_append, bl, ih, length_cons, add_mul]; omega

lemma es (k : ℕ) (ps : List Block) : k * (ps.map (fun p => f p.1)).sum ≤ (expn k ps).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [show expn k (p :: ps) = bd k p ++ expn k ps by simp [expn], sum_append, map_cons, sum_cons, mul_add]
    exact Nat.add_le_add (by simp [bd, sum_replicate]) ih

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma sv (t : ℤ) : (rt t) ^ 2 = v t blk := by norm_num [rt, v, blk, bv]; ring

end A

open A in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a362264.main) := by
  intro hf
  obtain ⟨B, hB⟩ := (hf.image fun n : ℕ => (digits 10 (n ^ 2)).length).bddAbove
  let k := B + 200
  let n := (rt (10 ^ (k + 3))).natAbs
  have he : n ^ 2 = ofDigits 10 (expn k blk) := Int.ofNat_inj.mp (by rw [cast_pow, Int.natAbs_pow_two, ev, sv])
  have hre : digits 10 (ofDigits 10 (expn k blk)) = expn k blk := by
    refine digits_ofDigits 10 (by decide) (expn k blk) (fun d hd => ?_) (fun _ => by unfold expn; rw [getLast_append_of_right_ne_nil _ _ (by decide)]; decide)
    rcases mem_append.mp hd with hd | hd
    · obtain ⟨p, _, hp⟩ := mem_flatMap.mp hd
      rcases mem_append.mp hp with hp | hp
      · exact lt_of_mem_digitsAppend (by decide) 3 d hp
      · obtain ⟨_, rfl⟩ := mem_replicate.mp hp; cases p.1 <;> decide
    · simp at hd; omega
  have hl : (digits 10 (n ^ 2)).length = 40 * (B + 200 + 3) + 3 := by rw [he, hre, el]; rfl
  have hs : (B + 200) * 342 ≤ (digits 10 (n ^ 2)).sum := by rw [he, hre]; exact es k blk
  have hn : 83 * (digits 10 (n ^ 2)).length < 10 * (digits 10 (n ^ 2)).sum := by omega
  have hb : (digits 10 (n ^ 2)).length ≤ B := hB ⟨n, hn, rfl⟩
  omega
