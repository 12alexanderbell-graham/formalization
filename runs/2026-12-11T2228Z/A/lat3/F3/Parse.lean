import F3.Defs
import QL.Close.Short.FP
import QL.Close.Short.ToPoly
import QL.Data.Basic.Loop
import QL.Data.Basic.List
import QL.Data.Basic.Unary
import QL.Data.Basic.Enc
import QL.Data.Index.List
import QL.Data.Index.Fun
import QL.Data.Number.Nat
import QL.Data.Number.Int
import QL.Data.Number.Rat
import QL.Data.Number.Fin
import QL.Data.Number.Binary
import QL.Data.Ring.ZMod
import QL.Num.Bits.Basic

/-! # R1: reader F's input word, parsed into the frozen decoder's input (run 2026-12-11T2228Z). Statement fixed.

Reader F writes every field as `encBits` of a bit string (`true, b` per bit, then `false`), except the sign bit of
each `z` entry, which comes bare before its `encBits` block. `r1_len`, `r1_body`, `r1_skip` read one block;
`r1_tails s` lists the suffixes of `s` after `0, 1, 2, …` blocks, `r1_blk s m` is the `m`-th block. The `z` part is
read the same way with `r1_zskip` (drop the sign bit, then a block). `r1_parse` builds the frozen decoder's input
with the dimensions clamped (`1 ≤ N, k, q`; `N, k ≤ |s|`; `t` is the length of a block, so `t ≤ |s|`). On reader
F's word it is `⟨N, k, q, t, samplesF t A j, z⟩` (`r1_parse_input`). Each piece is `Poly` in Anthropic's sense; the
frozen `secret` is composed through `hsec` (`FP.poly`, `Poly.le_given`) and `encSecret` is `Poly`. Model: run 1828Z's
`C3.Parse*` (reader A). -/

namespace F3

open QL QL.Common QL.P03

section R1
open ReaderLat3F
def r1_len (s : List Bool) : ℕ := (List.range s.length).findIdx fun m => !(s.getD (2 * m) false)
def r1_body (s : List Bool) : List Bool := (List.range (r1_len s)).map fun m => s.getD (2 * m + 1) false
def r1_skip (s : List Bool) : List Bool := s.drop (2 * r1_len s + 1)
def r1_zskip (s : List Bool) : List Bool := r1_skip s.tail
def r1_tails (s : List Bool) : List (List Bool) := List.iterate r1_skip s s.length
def r1_zits (s : List Bool) : List (List Bool) := List.iterate r1_zskip s s.length
def r1_blk (s : List Bool) (m : ℕ) : List Bool := r1_body ((r1_tails s).getD m [])

/-! ## Reading one block -/

theorem r1_encBits_cons (b : Bool) (l : List Bool) : encBits (b :: l) = true :: b :: encBits l := by
  simp [encBits]

theorem r1_length_encBits (l : List Bool) : (encBits l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [r1_encBits_cons]; simp [ih]; ring

theorem r1_getD_even (l rest : List Bool) :
    ∀ m, m ≤ l.length → (encBits l ++ rest).getD (2 * m) false = decide (m < l.length) := by
  induction l with
  | nil => intro m hm; simp at hm; subst hm; simp [encBits]
  | cons b l ih =>
    intro m hm
    cases m with
    | zero => simp [r1_encBits_cons]
    | succ m =>
      rw [r1_encBits_cons, show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
      simp only [List.cons_append, List.getD_cons_succ]
      rw [ih m (by simp at hm; omega)]
      simp

theorem r1_getD_odd (l rest : List Bool) :
    ∀ m (h : m < l.length), (encBits l ++ rest).getD (2 * m + 1) false = l[m] := by
  induction l with
  | nil => intro m hm; simp at hm
  | cons b l ih =>
    intro m hm
    cases m with
    | zero => simp [r1_encBits_cons]
    | succ m =>
      rw [r1_encBits_cons, show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring]
      simp only [List.cons_append, List.getD_cons_succ]
      rw [ih m (by simp at hm; omega)]
      simp

theorem r1_len_encBits (l rest : List Bool) : r1_len (encBits l ++ rest) = l.length := by
  have hL : l.length < (encBits l ++ rest).length := by simp [r1_length_encBits]; omega
  rw [r1_len, List.findIdx_eq (by simpa using hL)]
  refine ⟨?_, fun j hj => ?_⟩
  · have e := r1_getD_even l rest l.length le_rfl
    simp only [List.getD_eq_getElem?_getD] at e
    simp [e]
  · have e := r1_getD_even l rest j hj.le
    simp only [List.getD_eq_getElem?_getD] at e
    simp [e, hj]

theorem r1_body_encBits (l rest : List Bool) : r1_body (encBits l ++ rest) = l := by
  apply List.ext_getElem
  · simp [r1_body, r1_len_encBits]
  · intro n h1 h2
    simp only [r1_body, List.getElem_map, List.getElem_range]
    exact r1_getD_odd l rest n h2

theorem r1_skip_encBits (l rest : List Bool) : r1_skip (encBits l ++ rest) = rest := by
  rw [r1_skip, r1_len_encBits, ← r1_length_encBits]
  exact List.drop_left

theorem r1_zskip_encInt (b : Bool) (l rest : List Bool) : r1_zskip ((b :: encBits l) ++ rest) = rest := by
  rw [r1_zskip, List.cons_append, List.tail_cons, r1_skip_encBits]

/-! ## Iterating -/

theorem r1_iter {α : Type} (g : α → List Bool) (step : List Bool → List Bool) (h : ∀ x r, step (g x ++ r) = r)
    (rest : List Bool) : ∀ (m : ℕ) (L : List α), m ≤ L.length →
      step^[m] (L.flatMap g ++ rest) = (L.drop m).flatMap g ++ rest := by
  intro m
  induction m with
  | zero => intro L _; rfl
  | succ m ih =>
    intro L hL
    cases L with
    | nil => simp at hL
    | cons x L =>
      rw [Function.iterate_succ_apply, List.flatMap_cons, List.append_assoc, h, ih L (by simpa using hL)]
      rfl

theorem r1_length_flatMap {α : Type} (g : α → List Bool) (hg : ∀ x, 1 ≤ (g x).length) (L : List α) :
    L.length ≤ (L.flatMap g).length := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; have := hg x; omega

theorem r1_getD_iterate (f : List Bool → List Bool) (a : List Bool) (n m : ℕ) (h : m < n) :
    (List.iterate f a n).getD m [] = f^[m] a := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_iterate]

theorem r1_blk_of (L : List (List Bool)) (rest : List Bool) (m : ℕ) (x : List Bool) (h : L[m]? = some x) :
    r1_blk (L.flatMap encBits ++ rest) m = x := by
  obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have hlen : m < (L.flatMap encBits ++ rest).length := by
    have := r1_length_flatMap encBits (fun x => by rw [r1_length_encBits]; omega) L
    simp only [List.length_append]; omega
  rw [r1_blk, r1_tails, r1_getD_iterate _ _ _ _ hlen, r1_iter encBits r1_skip r1_skip_encBits rest m L hm.le,
    ← List.cons_getElem_drop_succ (h := hm), List.flatMap_cons, List.append_assoc, r1_body_encBits]

theorem r1_tail_of (L : List (List Bool)) (rest : List Bool) (h : L.length < (L.flatMap encBits ++ rest).length) :
    (r1_tails (L.flatMap encBits ++ rest)).getD L.length [] = rest := by
  rw [r1_tails, r1_getD_iterate _ _ _ _ h, r1_iter encBits r1_skip r1_skip_encBits rest _ L le_rfl,
    List.drop_length]
  rfl

def r1_g2 (p : Bool × List Bool) : List Bool := p.1 :: encBits p.2

theorem r1_zit_of (L : List (Bool × List Bool)) (m : ℕ) (p : Bool × List Bool) (h : L[m]? = some p) :
    ((r1_zits (L.flatMap r1_g2)).getD m []).headD false = p.1 ∧
      r1_body ((r1_zits (L.flatMap r1_g2)).getD m []).tail = p.2 := by
  obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have hlen : m < (L.flatMap r1_g2).length :=
    lt_of_lt_of_le hm (r1_length_flatMap r1_g2 (fun x => by simp [r1_g2]) L)
  have e := r1_iter r1_g2 r1_zskip (fun x r => r1_zskip_encInt x.1 x.2 r) [] m L hm.le
  rw [List.append_nil, List.append_nil] at e
  rw [r1_zits, r1_getD_iterate _ _ _ _ hlen, e, ← List.cons_getElem_drop_succ (h := hm), List.flatMap_cons]
  simp only [r1_g2, List.cons_append, List.headD_cons, List.tail_cons, r1_body_encBits, and_self]

/-! ## Reader F's word as blocks -/

def r1_L1 {N k q : ℕ} (A : Matrix (Fin k) (Fin N) (ZMod q)) (d : Fin N → List Bool) : List (List Bool) :=
  [q.bits, k.bits, N.bits] ++
    (List.ofFn fun i : Fin N => (List.ofFn fun r : Fin k => (A r i).val.bits) ++ [d i]).flatten

def r1_L2 {N : ℕ} (z : Fin N → Fin N → ℤ) : List (Bool × List Bool) :=
  (List.ofFn fun i : Fin N => List.ofFn fun l : Fin N => (decide (z i l < 0), (z i l).natAbs.bits)).flatten

theorem r1_flatMap_flatten {α : Type} (g : α → List Bool) (LL : List (List α)) :
    LL.flatten.flatMap g = (LL.map fun l => l.flatMap g).flatten := by
  induction LL with
  | nil => rfl
  | cons l LL ih => simp [ih]

theorem r1_flatMap_ofFn {α : Type} {n : ℕ} (g : α → List Bool) (f : Fin n → α) :
    (List.ofFn f).flatMap g = (List.ofFn fun i => g (f i)).flatten := by
  simp [List.flatMap_def, List.map_ofFn, Function.comp_def]

theorem r1_inputWord_eq {N k q : ℕ} (A : Matrix (Fin k) (Fin N) (ZMod q)) (d : Fin N → List Bool)
    (z : Fin N → Fin N → ℤ) : inputWord A d z = (r1_L1 A d).flatMap encBits ++ (r1_L2 z).flatMap r1_g2 := by
  simp only [inputWord, r1_L1, r1_L2, encNat, encInt, r1_g2, List.flatMap_append, r1_flatMap_flatten,
    r1_flatMap_ofFn, List.map_ofFn, Function.comp_def, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc]

/-- An entry of a flattened list of blocks of one length. -/
theorem r1_getElem?_flatten_ofFn {α : Type} {c : ℕ} :
    ∀ {n : ℕ} (f : Fin n → List α), (∀ i, (f i).length = c) → ∀ (i : Fin n) (r : ℕ), r < c →
      (List.ofFn f).flatten[i * c + r]? = (f i)[r]?
  | 0, _, _, i, _, _ => i.elim0
  | n + 1, f, hf, i, r, hr => by
    rw [List.ofFn_succ, List.flatten_cons]
    cases i using Fin.cases with
    | zero => simpa using List.getElem?_append_left (by rw [hf]; exact hr)
    | succ i =>
      rw [Fin.val_succ, List.getElem?_append_right (by rw [hf, Nat.add_mul]; omega), hf,
        show (i.1 + 1) * c + r - c = i * c + r by rw [Nat.add_mul]; omega]
      exact r1_getElem?_flatten_ofFn (fun i => f i.succ) (fun i => hf _) i r hr

theorem r1_length_flatten_ofFn {α : Type} {c n : ℕ} (f : Fin n → List α) (hf : ∀ i, (f i).length = c) :
    (List.ofFn f).flatten.length = n * c := by
  simp [List.length_flatten, Function.comp_def, hf, List.sum_replicate]

section
variable {N k q : ℕ} (A : Matrix (Fin k) (Fin N) (ZMod q)) (d : Fin N → List Bool) (z : Fin N → Fin N → ℤ)

theorem r1_length_L1 : (r1_L1 A d).length = 3 + N * (k + 1) := by
  rw [r1_L1, List.length_append, r1_length_flatten_ofFn (c := k + 1) _ (fun _ => by simp)]; rfl

theorem r1_length_L2 : (r1_L2 z).length = N * N := by
  rw [r1_L2, r1_length_flatten_ofFn (c := N) _ (fun _ => by simp)]

theorem r1_L1_a (i : Fin N) (r : Fin k) : (r1_L1 A d)[3 + i * (k + 1) + r]? = some (A r i).val.bits := by
  rw [r1_L1, show 3 + i * (k + 1) + r = 3 + (i * (k + 1) + r) by omega,
    List.getElem?_append_right (by simp), show (3 + (i * (k + 1) + r) - [q.bits, k.bits, N.bits].length) =
      i * (k + 1) + r by simp,
    r1_getElem?_flatten_ofFn _ (fun _ => by simp) i r (by omega), List.getElem?_append_left (by simp)]
  simp

theorem r1_L1_d (i : Fin N) : (r1_L1 A d)[3 + i * (k + 1) + k]? = some (d i) := by
  rw [r1_L1, show 3 + i * (k + 1) + k = 3 + (i * (k + 1) + k) by omega,
    List.getElem?_append_right (by simp), show (3 + (i * (k + 1) + k) - [q.bits, k.bits, N.bits].length) =
      i * (k + 1) + k by simp,
    r1_getElem?_flatten_ofFn _ (fun _ => by simp) i k (by omega), List.getElem?_append_right (by simp)]
  simp

theorem r1_L2_z (i l : Fin N) : (r1_L2 z)[i * N + l]? = some (decide (z i l < 0), (z i l).natAbs.bits) := by
  rw [r1_L2, r1_getElem?_flatten_ofFn _ (fun _ => by simp) i l l.2]
  simp

end

theorem r1_digits_reverse (t j : ℕ) : (digitsOf t j).reverse = (List.range t).map j.testBit := by
  apply List.ext_getElem
  · simp [digitsOf]
  · intro n h1 h2
    simp only [digitsOf, List.getElem_reverse, List.getElem_ofFn, List.getElem_map, List.getElem_range]
    simp at h1 h2
    congr 1
    simp; omega

/-! ## The parser -/

def r1_val (s : List Bool) (m : ℕ) : ℕ := natOfBits (r1_blk s m)

def r1_qP (s : List Bool) : ℕ := max 1 (r1_val s 0)
def r1_kP (s : List Bool) : ℕ := max 1 (min (r1_val s 1) s.length)
def r1_NP (s : List Bool) : ℕ := max 1 (min (r1_val s 2) s.length)
def r1_tP (s : List Bool) : ℕ := (r1_blk s (3 + r1_kP s)).length

/-- The `z` part: what follows the `3 + N (k + 1)` blocks of the header and the samples. -/
def r1_ztail (s : List Bool) : List Bool := (r1_tails s).getD (3 + r1_NP s * (r1_kP s + 1)) []

def r1_intOf (b : Bool) (n : ℕ) : ℤ := if b = true then -(n : ℤ) else (n : ℤ)

/-- The `m`-th entry of the `z` part. -/
def r1_zv (s : List Bool) (m : ℕ) : ℤ :=
  r1_intOf (((r1_zits (r1_ztail s)).getD m []).headD false)
    (natOfBits (r1_body ((r1_zits (r1_ztail s)).getD m []).tail))

def r1_mat (s : List Bool) (N k q : ℕ) : Matrix (Fin N) (Fin k) (ZMod q) :=
  Matrix.of fun i r => ((r1_val s (3 + i * (k + 1) + r) : ℕ) : ZMod q)

def r1_vec (s : List Bool) (N k t : ℕ) : Fin N → ZMod (2 ^ t) :=
  fun i => ((natOfBits (r1_blk s (3 + i * (k + 1) + k)).reverse : ℕ) : ZMod (2 ^ t))

def r1_zG (s : List Bool) (N : ℕ) : Fin N → RatVector N := fun i l => ((r1_zv s (i * N + l) : ℤ) : ℚ)

def r1_body3 (s : List Bool) (N k q t : ℕ) : Samples (ZMod q) (ZMod (2 ^ t)) N k × (Fin N → RatVector N) :=
  ((r1_mat s N k q, r1_vec s N k t), r1_zG s N)

/-- The parser: reader F's word to the frozen decoder's input. -/
def r1_parse (s : List Bool) : {x : C3.InputC // 1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ 1 ≤ x.2.2.1} :=
  ⟨⟨r1_NP s, r1_kP s, r1_qP s, r1_tP s, r1_body3 s (r1_NP s) (r1_kP s) (r1_qP s) (r1_tP s)⟩,
    le_max_left _ _, le_max_left _ _, le_max_left _ _⟩

/-! ## Correctness on reader F's words -/

theorem r1_intOf_eq (z : ℤ) : r1_intOf (decide (z < 0)) (natOfBits z.natAbs.bits) = z := by
  rw [natOfBits_bits, r1_intOf]
  by_cases h : z < 0
  · rw [if_pos (by simpa using h), Int.ofNat_natAbs_of_nonpos h.le, neg_neg]
  · rw [if_neg (by simpa using h), Int.natAbs_of_nonneg (not_lt.1 h)]

theorem r1_parse_input {N k q t : ℕ} (A : Matrix (Fin k) (Fin N) (ZMod q)) (j : Fin N → ℕ)
    (z : Fin N → Fin N → ℤ) (hk : 1 ≤ k) (hN : 1 ≤ N) (hq : 2 ≤ q) (hj : ∀ i, j i < 2 ^ t) :
    (r1_parse (inputWord A (fun i => digitsOf t (j i)) z)).1 =
      ⟨N, k, q, t, (samplesF t A j, fun i l => (z i l : ℚ))⟩ := by
  have : NeZero q := ⟨by omega⟩
  set d : Fin N → List Bool := fun i => digitsOf t (j i)
  set S := inputWord A d z with hSdef
  have hS : S = (r1_L1 A d).flatMap encBits ++ (r1_L2 z).flatMap r1_g2 := r1_inputWord_eq A d z
  have h1 : (r1_L1 A d).length ≤ ((r1_L1 A d).flatMap encBits).length :=
    r1_length_flatMap encBits (fun x => by rw [r1_length_encBits]; omega) _
  have h2 : (r1_L2 z).length ≤ ((r1_L2 z).flatMap r1_g2).length :=
    r1_length_flatMap r1_g2 (fun x => by simp [r1_g2]) _
  have hNN : 1 ≤ N * N := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hlen : (r1_L1 A d).length < S.length := by
    rw [hS, List.length_append]; rw [r1_length_L2] at h2; omega
  have hL1 := r1_length_L1 A d
  have hNk : k ≤ N * (k + 1) := le_trans (Nat.le_succ k) (Nat.le_mul_of_pos_left _ hN)
  have hN1 : N ≤ N * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have blk : ∀ m x, (r1_L1 A d)[m]? = some x → r1_blk S m = x := fun m x h => by
    rw [hS]; exact r1_blk_of _ _ m x h
  have v0 : r1_val S 0 = q := by rw [r1_val, blk 0 _ rfl, natOfBits_bits]
  have v1 : r1_val S 1 = k := by rw [r1_val, blk 1 _ rfl, natOfBits_bits]
  have v2 : r1_val S 2 = N := by rw [r1_val, blk 2 _ rfl, natOfBits_bits]
  have hqP : r1_qP S = q := by rw [r1_qP, v0]; omega
  have hkP : r1_kP S = k := by rw [r1_kP, v1]; omega
  have hNP : r1_NP S = N := by rw [r1_NP, v2]; omega
  have htP : r1_tP S = t := by
    rw [r1_tP, hkP, blk _ (d ⟨0, hN⟩) (by simpa using r1_L1_d A d ⟨0, hN⟩)]
    simp [d, digitsOf]
  have hzt : r1_ztail S = (r1_L2 z).flatMap r1_g2 := by
    rw [r1_ztail, hNP, hkP, ← hL1]
    rw [hS] at hlen ⊢
    exact r1_tail_of _ _ hlen
  have hbody : r1_body3 S N k q t = (samplesF t A j, fun i l => (z i l : ℚ)) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · ext i r
      simp only [r1_body3, r1_mat, samplesF, Matrix.of_apply, r1_val, blk _ _ (r1_L1_a A d i r), natOfBits_bits,
        ZMod.natCast_zmod_val]
    · funext i
      simp only [r1_body3, r1_vec, samplesF, blk _ _ (r1_L1_d A d i), d, r1_digits_reverse]
      rw [← lowBits, natOfBits_lowBits, Nat.mod_eq_of_lt (hj i)]
    · funext i l
      obtain ⟨e1, e2⟩ := r1_zit_of _ _ _ (r1_L2_z z i l)
      simp only [r1_body3, r1_zG, r1_zv, hzt, e1, e2, r1_intOf_eq]
  generalize S = S' at hNP hkP hqP htP hbody
  show (⟨r1_NP S', r1_kP S', r1_qP S', r1_tP S', r1_body3 S' (r1_NP S') (r1_kP S') (r1_qP S') (r1_tP S')⟩ :
    C3.InputC) = _
  rw [hNP, hkP, hqP, htP, hbody]

/-! ## Polynomial time -/

section
variable {Γ : Ctx} {s : Γ.ι → List Bool}

theorem r1_poly_len (hs : Poly Γ s) : Poly Γ fun i => r1_len (s i) :=
  (Poly.list_range hs.un_length).list_findIdx
    (hs.weaken.list_getD ((QL.Poly.const 2).nat_mul Poly.var) (QL.Poly.const false)).bool_not

theorem r1_un_len (hs : Poly Γ s) : PolyU Γ fun i => r1_len (s i) :=
  (Poly.list_range hs.un_length).un_findIdx
    (hs.weaken.list_getD ((QL.Poly.const 2).nat_mul Poly.var) (QL.Poly.const false)).bool_not

theorem r1_poly_body (hs : Poly Γ s) : Poly Γ fun i => r1_body (s i) :=
  (Poly.list_range (r1_un_len hs)).list_map
    (hs.weaken.list_getD (((QL.Poly.const 2).nat_mul Poly.var).nat_add (QL.Poly.const 1)) (QL.Poly.const false))

theorem r1_poly_skip (hs : Poly Γ s) : Poly Γ fun i => r1_skip (s i) :=
  Poly.list_drop (((QL.Poly.const 2).nat_mul (r1_poly_len hs)).nat_add (QL.Poly.const 1)) hs

theorem r1_poly_zskip (hs : Poly Γ s) : Poly Γ fun i => r1_zskip (s i) := r1_poly_skip hs.list_tail

theorem r1_skip_sublist (j : ℕ) (s : List Bool) : (r1_skip^[j] s).Sublist s := by
  induction j with
  | zero => exact List.Sublist.refl _
  | succ j ih => rw [Function.iterate_succ_apply']; exact (List.drop_sublist _ _).trans ih

theorem r1_zskip_sublist (j : ℕ) (s : List Bool) : (r1_zskip^[j] s).Sublist s := by
  induction j with
  | zero => exact List.Sublist.refl _
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ((List.drop_sublist _ _).trans (List.tail_sublist _)).trans ih

theorem r1_poly_tails (hs : Poly Γ s) : Poly Γ fun i => r1_tails (s i) :=
  Poly.list_iterate (f := fun _ => r1_skip) hs.un_length hs (r1_poly_skip Poly.var)
    ((Small.sublist hs).mono fun i _x ⟨j, _, e⟩ => e ▸ r1_skip_sublist j (s i))

theorem r1_poly_zits (hs : Poly Γ s) : Poly Γ fun i => r1_zits (s i) :=
  Poly.list_iterate (f := fun _ => r1_zskip) hs.un_length hs (r1_poly_zskip Poly.var)
    ((Small.sublist hs).mono fun i _x ⟨j, _, e⟩ => e ▸ r1_zskip_sublist j (s i))

theorem r1_poly_blk {m : Γ.ι → ℕ} (hs : Poly Γ s) (hm : Poly Γ m) : Poly Γ fun i => r1_blk (s i) (m i) :=
  r1_poly_body ((r1_poly_tails hs).list_getD hm Poly.nil)

theorem r1_poly_val {m : Γ.ι → ℕ} (hs : Poly Γ s) (hm : Poly Γ m) : Poly Γ fun i => r1_val (s i) (m i) :=
  (r1_poly_blk hs hm).nat_ofBits

theorem r1_un_one : PolyU Γ fun _ => 1 := QL.Poly.const _

theorem r1_un_NP (hs : Poly Γ s) : PolyU Γ fun i => r1_NP (s i) :=
  Poly.un_max r1_un_one (Poly.un_min_right (r1_poly_val hs (QL.Poly.const 2)) hs.un_length)

theorem r1_un_kP (hs : Poly Γ s) : PolyU Γ fun i => r1_kP (s i) :=
  Poly.un_max r1_un_one (Poly.un_min_right (r1_poly_val hs (QL.Poly.const 1)) hs.un_length)

theorem r1_poly_qP (hs : Poly Γ s) : Poly Γ fun i => r1_qP (s i) :=
  (QL.Poly.const 1).nat_max (r1_poly_val hs (QL.Poly.const 0))

theorem r1_un_tP (hs : Poly Γ s) : PolyU Γ fun i => r1_tP (s i) :=
  (r1_poly_blk hs ((QL.Poly.const 3).nat_add (r1_un_kP hs).toPoly)).un_length

theorem r1_poly_ztail (hs : Poly Γ s) : Poly Γ fun i => r1_ztail (s i) :=
  (r1_poly_tails hs).list_getD ((QL.Poly.const 3).nat_add
    ((r1_un_NP hs).toPoly.nat_mul ((r1_un_kP hs).toPoly.nat_add (QL.Poly.const 1)))) Poly.nil

theorem r1_poly_intOf {b : Γ.ι → Bool} {n : Γ.ι → ℕ} (hb : Poly Γ b) (hn : Poly Γ n) :
    Poly Γ fun i => r1_intOf (b i) (n i) :=
  Poly.ite' hb.eq_true hn.int_natCast.int_neg hn.int_natCast

theorem r1_poly_zv {m : Γ.ι → ℕ} (hs : Poly Γ s) (hm : Poly Γ m) : Poly Γ fun i => r1_zv (s i) (m i) := by
  have hz : Poly Γ fun i => (r1_zits (r1_ztail (s i))).getD (m i) [] :=
    (r1_poly_zits (r1_poly_ztail hs)).list_getD hm Poly.nil
  exact r1_poly_intOf (hz.list_headD (QL.Poly.const false)) (r1_poly_body hz.list_tail).nat_ofBits

theorem r1_poly_body3 (hs : Poly Γ s) :
    Poly Γ fun i => r1_body3 (s i) (r1_NP (s i)) (r1_kP (s i)) (r1_qP (s i)) (r1_tP (s i)) := by
  have hN := r1_un_NP hs
  have hk := r1_un_kP hs
  have hq := r1_poly_qP hs
  have ht := r1_un_tP hs
  have hNb := hN.toPoly
  have hkb := hk.toPoly
  have hA : Poly Γ fun i => r1_mat (s i) (r1_NP (s i)) (r1_kP (s i)) (r1_qP (s i)) := by
    refine Poly.of_enc (a := fun i => fun (x : Fin (r1_NP (s i))) (y : Fin (r1_kP (s i))) =>
      ((r1_val (s i) (3 + x * (r1_kP (s i) + 1) + y) : ℕ) : ZMod (r1_qP (s i)))) ?_ fun _ => rfl
    refine Poly.lam (PolyEnum.fin hN) ?_
    refine Poly.lam (PolyEnum.fin hk.weaken) ?_
    exact Poly.zmod_natCast hq.weaken.weaken (r1_poly_val hs.weaken.weaken
      (((QL.Poly.const 3).nat_add (Poly.var.weaken.fin_val.nat_mul
        (hkb.weaken.weaken.nat_add (QL.Poly.const 1)))).nat_add Poly.var.fin_val))
  have hb : Poly Γ fun i => r1_vec (s i) (r1_NP (s i)) (r1_kP (s i)) (r1_tP (s i)) := by
    refine Poly.lam (PolyEnum.fin hN) ?_
    exact Poly.zmod_natCast ((QL.Poly.const 2).nat_pow ht).weaken (r1_poly_blk hs.weaken
      (((QL.Poly.const 3).nat_add (Poly.var.fin_val.nat_mul (hkb.weaken.nat_add (QL.Poly.const 1)))).nat_add
        hkb.weaken)).list_reverse.nat_ofBits
  have hz : Poly Γ fun i => r1_zG (s i) (r1_NP (s i)) := by
    refine Poly.lam (PolyEnum.fin hN) ?_
    refine Poly.lam (PolyEnum.fin hN.weaken) ?_
    exact (r1_poly_zv hs.weaken.weaken
      ((Poly.var.weaken.fin_val.nat_mul hNb.weaken.weaken).nat_add Poly.var.fin_val)).rat_intCast
  exact ((hA.mk hb).mk hz).congr fun _ => rfl

theorem r1_poly_parse : Poly (.given fun s : List Bool => s) fun s => (r1_parse s).1.2.2.2.2 :=
  (r1_poly_body3 Poly.given).of_enc fun _ => rfl

theorem r1_poly_encNat {n : Γ.ι → ℕ} (h : Poly Γ n) : Poly Γ fun i => encNat (n i) :=
  ((h.nat_bits.list_flatMap (f := fun _ b => [true, b])
    (Poly.cons (QL.Poly.const true) (Poly.cons Poly.var Poly.nil))).list_append
      (QL.Poly.const [false])).congr fun _ => rfl

theorem r1_poly_encSecret {k q : Γ.ι → ℕ} {v : ∀ i, Fin (k i) → ZMod (q i)} (hv : Poly Γ v) :
    Poly Γ fun i => encSecret (v i) :=
  ((Poly.fun_map (φ := fun _ x => encNat x.val) hv (r1_poly_encNat Poly.var.zmod_val)).ofFn_fun.list_flatten).congr
    fun _ => rfl

end

end R1

theorem fp_readerF (secret : C3.SecretFn) (hsec : C3.SecretFP secret) :
    ∃ F : List Bool → List Bool, FP (fun s : List Bool => s) F ∧
      ∀ (N k q t : ℕ) (A : Matrix (Fin k) (Fin N) (ZMod q)) (j : Fin N → ℕ) (z : Fin N → Fin N → ℤ),
        1 ≤ k → 1 ≤ N → 2 ≤ q → (∀ i, j i < 2 ^ t) →
        F (ReaderLat3F.inputWord A (fun i => digitsOf t (j i)) z) =
          ReaderLat3F.encSecret (secret (samplesF t A j, fun i l => (z i l : ℚ))) := by
  have hpoly : Poly (.given fun s : List Bool => s) fun s => secret (r1_parse s).1.2.2.2.2 :=
    (FP.poly hsec).le (Poly.le_given r1_poly_parse)
  refine ⟨fun s => ReaderLat3F.encSecret (secret (r1_parse s).1.2.2.2.2), (r1_poly_encSecret hpoly).fp, ?_⟩
  intro N k q t A j z hk hN hq hj
  let G : C3.InputC → List Bool := fun x => ReaderLat3F.encSecret (secret x.2.2.2.2)
  show G (r1_parse (ReaderLat3F.inputWord A (fun i => digitsOf t (j i)) z)).1 =
    G ⟨N, k, q, t, (samplesF t A j, fun i l => (z i l : ℚ))⟩
  rw [r1_parse_input A j z hk hN hq hj]

end F3

#print axioms F3.fp_readerF
