import G3.Defs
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

/-! # P: reader G's input word, parsed into the frozen decoder's input (run 2026-12-12T0428Z). Statement fixed.

Reader G's word (`ReaderLat3G.encInput`): `encNat k`, `encNat N`, `encNat q`, the entries `A r i` (row `r < k` outer,
column `i < N` inner) by `encNat`, the `b_i` by `encRat` (`encInt num`, then `encNat den`), the `z_i` entries by
`encInt` (`i` outer). `encNat n` writes each binary digit of `n` (little endian) as two bits (`1 ↦ 0,1`, `0 ↦ 0,0`),
then the separator `1,0`; `encInt` puts a sign symbol (`0,1` negative, `0,0` otherwise) before `encNat |z|`.
The parser builds the frozen decoder's input with `P = |w|` digits: the residue of `b_i` is `⌊b_i 2^P⌋`, which for
`b_i = num/den ≥ 0` is `num · 2^P / den` (natural division). Dimensions are clamped on other words as needed
(model: run 2026-12-11T2228Z's `F3.r1_parse`).

Every field of reader G's word is one block `p_enc l = (l.flatMap fun b => [false, b]) ++ [true, false]`: for
`encNat n` the bits `l` are `n.bits`, and for `encInt z` they are `decide (z < 0) :: z.natAbs.bits`, because the sign
symbol `0, s` is itself shaped like a digit. So the whole word is `(p_L A b z).flatMap p_enc` for the list of bit
lists `p_L` (`p_encInput_eq`), and one reader (`p_len`, `p_body`, `p_skip`, `p_tails`, `p_blk`) serves every field. -/

namespace G3

open QL QL.Common QL.P03

section P
open ReaderLat3G

/-! ## One encoded field -/

/-- Reader G's block of a bit list: each bit `b` as `false, b`, then the separator `true, false`. -/
def p_enc (l : List Bool) : List Bool := (l.flatMap fun b => [false, b]) ++ [true, false]

theorem p_enc_cons (b : Bool) (l : List Bool) : p_enc (b :: l) = false :: b :: p_enc l := by
  simp [p_enc]

theorem p_length_enc (l : List Bool) : (p_enc l).length = 2 * l.length + 2 := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [p_enc_cons]; simp only [List.length_cons, ih]; omega

/-- `encNat` is a block of the binary digits of `n`. -/
theorem p_encNat_eq (n : ℕ) : encNat n = p_enc n.bits := by
  rw [encNat, p_enc, Nat.digits_two_eq_bits, List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro b _
  cases b <;> rfl

/-- `encInt` is a block too: its sign symbol is shaped like a digit. -/
theorem p_encInt_eq (z : ℤ) : encInt z = p_enc (decide (z < 0) :: z.natAbs.bits) := by
  rw [encInt, p_encNat_eq, p_enc_cons]
  by_cases h : z < 0 <;> simp [h]

/-! ## Reading one block -/

/-- The number of digits of the block at the head of `s`: the first even position holding `true`. -/
def p_len (s : List Bool) : ℕ := (List.range s.length).findIdx fun m => s.getD (2 * m) false

/-- The digits of the block at the head of `s`. -/
def p_body (s : List Bool) : List Bool := (List.range (p_len s)).map fun m => s.getD (2 * m + 1) false

/-- What follows the block at the head of `s`. -/
def p_skip (s : List Bool) : List Bool := s.drop (2 * p_len s + 2)

/-- The suffixes of `s` after `0, 1, 2, …` blocks. -/
def p_tails (s : List Bool) : List (List Bool) := List.iterate p_skip s s.length

/-- The digits of the `m`-th block of `s`. -/
def p_blk (s : List Bool) (m : ℕ) : List Bool := p_body ((p_tails s).getD m [])

theorem p_getD_even (l rest : List Bool) :
    ∀ m, m ≤ l.length → (p_enc l ++ rest).getD (2 * m) false = !decide (m < l.length) := by
  induction l with
  | nil => intro m hm; simp at hm; subst hm; simp [p_enc]
  | cons b l ih =>
    intro m hm
    cases m with
    | zero => simp [p_enc_cons]
    | succ m =>
      rw [p_enc_cons, show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
      simp only [List.cons_append, List.getD_cons_succ]
      rw [ih m (by simp at hm; omega)]
      simp

theorem p_getD_odd (l rest : List Bool) :
    ∀ m (h : m < l.length), (p_enc l ++ rest).getD (2 * m + 1) false = l[m] := by
  induction l with
  | nil => intro m hm; simp at hm
  | cons b l ih =>
    intro m hm
    cases m with
    | zero => simp [p_enc_cons]
    | succ m =>
      rw [p_enc_cons, show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring]
      simp only [List.cons_append, List.getD_cons_succ]
      rw [ih m (by simp at hm; omega)]
      simp

theorem p_len_enc (l rest : List Bool) : p_len (p_enc l ++ rest) = l.length := by
  have hL : l.length < (p_enc l ++ rest).length := by
    rw [List.length_append, p_length_enc]; omega
  rw [p_len, List.findIdx_eq (by simpa using hL)]
  refine ⟨?_, fun j hj => ?_⟩
  · have e := p_getD_even l rest l.length le_rfl
    simp only [List.getD_eq_getElem?_getD] at e
    simp [e]
  · have e := p_getD_even l rest j hj.le
    simp only [List.getD_eq_getElem?_getD] at e
    simp [e, hj]

theorem p_body_enc (l rest : List Bool) : p_body (p_enc l ++ rest) = l := by
  apply List.ext_getElem
  · simp [p_body, p_len_enc]
  · intro n h1 h2
    simp only [p_body, List.getElem_map, List.getElem_range]
    exact p_getD_odd l rest n h2

theorem p_skip_enc (l rest : List Bool) : p_skip (p_enc l ++ rest) = rest := by
  rw [p_skip, p_len_enc, ← p_length_enc]
  exact List.drop_left

/-! ## Iterating -/

theorem p_iter {α : Type} (g : α → List Bool) (step : List Bool → List Bool) (h : ∀ x r, step (g x ++ r) = r)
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

theorem p_length_flatMap {α : Type} (g : α → List Bool) (hg : ∀ x, 1 ≤ (g x).length) (L : List α) :
    L.length ≤ (L.flatMap g).length := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; have := hg x; omega

theorem p_getD_iterate (f : List Bool → List Bool) (a : List Bool) (n m : ℕ) (h : m < n) :
    (List.iterate f a n).getD m [] = f^[m] a := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_iterate]

theorem p_blk_of (L : List (List Bool)) (rest : List Bool) (m : ℕ) (x : List Bool) (h : L[m]? = some x) :
    p_blk (L.flatMap p_enc ++ rest) m = x := by
  obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have hlen : m < (L.flatMap p_enc ++ rest).length := by
    have := p_length_flatMap p_enc (fun x => by rw [p_length_enc]; omega) L
    simp only [List.length_append]; omega
  rw [p_blk, p_tails, p_getD_iterate _ _ _ _ hlen, p_iter p_enc p_skip p_skip_enc rest m L hm.le,
    ← List.cons_getElem_drop_succ (h := hm), List.flatMap_cons, List.append_assoc, p_body_enc]

/-! ## Reader G's word as blocks -/

theorem p_flatMap_flatten {α : Type} (g : α → List Bool) (LL : List (List α)) :
    LL.flatten.flatMap g = (LL.map fun l => l.flatMap g).flatten := by
  induction LL with
  | nil => rfl
  | cons l LL ih => simp [ih]

theorem p_flatMap_ofFn {α : Type} {n : ℕ} (g : α → List Bool) (f : Fin n → α) :
    (List.ofFn f).flatMap g = (List.ofFn fun i => g (f i)).flatten := by
  simp [List.flatMap_def, List.map_ofFn, Function.comp_def]

theorem p_flatMap_finRange {α : Type} {n : ℕ} (g : Fin n → List α) :
    (List.finRange n).flatMap g = (List.ofFn g).flatten := by
  rw [List.flatMap_def, ← List.ofFn_eq_map]

/-- The blocks of reader G's word: `k`, `N`, `q`; the entries of `A` row by row; for each `b_i` the signed numerator
and the denominator; the entries of `z`. -/
def p_L {k N q : ℕ} (A : Fin k → Fin N → Fin q) (b : Fin N → ℚ) (z : Fin N → Fin N → ℤ) : List (List Bool) :=
  [k.bits, N.bits, q.bits] ++
    (List.ofFn fun r : Fin k => List.ofFn fun i : Fin N => (A r i).val.bits).flatten ++
    (List.ofFn fun i : Fin N =>
      [decide ((b i).num < 0) :: (b i).num.natAbs.bits, (b i).den.bits]).flatten ++
    (List.ofFn fun i : Fin N =>
      List.ofFn fun c : Fin N => decide (z i c < 0) :: (z i c).natAbs.bits).flatten

theorem p_encInput_eq {k N q : ℕ} (A : Fin k → Fin N → Fin q) (b : Fin N → ℚ) (z : Fin N → Fin N → ℤ) :
    encInput k N q A b z = (p_L A b z).flatMap p_enc := by
  simp only [encInput, p_L, encRat, p_encNat_eq, p_encInt_eq, List.flatMap_append, p_flatMap_flatten,
    p_flatMap_ofFn, p_flatMap_finRange, List.map_ofFn, Function.comp_def, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]

/-- An entry of a flattened list of blocks of one length. -/
theorem p_getElem?_flatten_ofFn {α : Type} {c : ℕ} :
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
      exact p_getElem?_flatten_ofFn (fun i => f i.succ) (fun i => hf _) i r hr

theorem p_length_flatten_ofFn {α : Type} {c n : ℕ} (f : Fin n → List α) (hf : ∀ i, (f i).length = c) :
    (List.ofFn f).flatten.length = n * c := by
  simp [List.length_flatten, Function.comp_def, hf, List.sum_replicate]

section
variable {k N q : ℕ} (A : Fin k → Fin N → Fin q) (b : Fin N → ℚ) (z : Fin N → Fin N → ℤ)

theorem p_lenA : (List.ofFn fun r : Fin k => List.ofFn fun i : Fin N => (A r i).val.bits).flatten.length
    = k * N := p_length_flatten_ofFn (c := N) _ (fun _ => by simp)

theorem p_lenb : (List.ofFn fun i : Fin N =>
    [decide ((b i).num < 0) :: (b i).num.natAbs.bits, (b i).den.bits]).flatten.length = N * 2 :=
  p_length_flatten_ofFn (c := 2) _ (fun _ => by simp)

theorem p_lenz : (List.ofFn fun i : Fin N =>
    List.ofFn fun c : Fin N => decide (z i c < 0) :: (z i c).natAbs.bits).flatten.length = N * N :=
  p_length_flatten_ofFn (c := N) _ (fun _ => by simp)

theorem p_length_L : (p_L A b z).length = 3 + k * N + N * 2 + N * N := by
  rw [p_L]
  simp only [List.length_append, List.length_cons, List.length_nil, p_lenA, p_lenb, p_lenz]

theorem p_L_k : (p_L A b z)[0]? = some k.bits := by rw [p_L]; simp

theorem p_L_N : (p_L A b z)[1]? = some N.bits := by rw [p_L]; simp

theorem p_L_q : (p_L A b z)[2]? = some q.bits := by rw [p_L]; simp

theorem p_L_A (r : Fin k) (i : Fin N) : (p_L A b z)[3 + r * N + i]? = some (A r i).val.bits := by
  have hlt : (r : ℕ) * N + (i : ℕ) < k * N :=
    calc (r : ℕ) * N + (i : ℕ) < r * N + N := by omega
      _ = ((r : ℕ) + 1) * N := by ring
      _ ≤ k * N := Nat.mul_le_mul_right _ r.2
  rw [p_L, show 3 + r * N + (i : ℕ) = 3 + (r * N + i) by omega, List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by simp), show 3 + (r * N + (i : ℕ)) - [k.bits, N.bits, q.bits].length =
      r * N + i by simp,
    List.getElem?_append_left (by rw [p_lenA]; exact hlt),
    p_getElem?_flatten_ofFn _ (fun _ => by simp) r i i.2]
  simp

theorem p_L_bnum (i : Fin N) :
    (p_L A b z)[3 + k * N + 2 * (i : ℕ)]? = some (decide ((b i).num < 0) :: (b i).num.natAbs.bits) := by
  have hi := i.2
  rw [p_L, show 3 + k * N + 2 * (i : ℕ) = 3 + (k * N + ((i : ℕ) * 2 + 0)) by omega, List.append_assoc,
    List.append_assoc, List.getElem?_append_right (by simp),
    show 3 + (k * N + ((i : ℕ) * 2 + 0)) - [k.bits, N.bits, q.bits].length = k * N + ((i : ℕ) * 2 + 0) by simp,
    List.getElem?_append_right (by rw [p_lenA]; omega), p_lenA,
    show k * N + ((i : ℕ) * 2 + 0) - k * N = (i : ℕ) * 2 + 0 by omega,
    List.getElem?_append_left (by rw [p_lenb]; omega),
    p_getElem?_flatten_ofFn _ (fun _ => by simp) i 0 (by omega)]
  simp

theorem p_L_bden (i : Fin N) : (p_L A b z)[3 + k * N + 2 * (i : ℕ) + 1]? = some (b i).den.bits := by
  have hi := i.2
  rw [p_L, show 3 + k * N + 2 * (i : ℕ) + 1 = 3 + (k * N + ((i : ℕ) * 2 + 1)) by omega, List.append_assoc,
    List.append_assoc, List.getElem?_append_right (by simp),
    show 3 + (k * N + ((i : ℕ) * 2 + 1)) - [k.bits, N.bits, q.bits].length = k * N + ((i : ℕ) * 2 + 1) by simp,
    List.getElem?_append_right (by rw [p_lenA]; omega), p_lenA,
    show k * N + ((i : ℕ) * 2 + 1) - k * N = (i : ℕ) * 2 + 1 by omega,
    List.getElem?_append_left (by rw [p_lenb]; omega),
    p_getElem?_flatten_ofFn _ (fun _ => by simp) i 1 (by omega)]
  simp

theorem p_L_z (i c : Fin N) :
    (p_L A b z)[3 + k * N + N * 2 + ((i : ℕ) * N + c)]? =
      some (decide (z i c < 0) :: (z i c).natAbs.bits) := by
  have hc := c.2
  have hlt : (i : ℕ) * N + (c : ℕ) < N * N :=
    calc (i : ℕ) * N + (c : ℕ) < i * N + N := by omega
      _ = ((i : ℕ) + 1) * N := by ring
      _ ≤ N * N := Nat.mul_le_mul_right _ i.2
  rw [p_L, show 3 + k * N + N * 2 + ((i : ℕ) * N + (c : ℕ)) =
      3 + (k * N + (N * 2 + ((i : ℕ) * N + (c : ℕ)))) by omega, List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by simp),
    show 3 + (k * N + (N * 2 + ((i : ℕ) * N + (c : ℕ)))) - [k.bits, N.bits, q.bits].length =
      k * N + (N * 2 + ((i : ℕ) * N + (c : ℕ))) by simp,
    List.getElem?_append_right (by rw [p_lenA]; omega), p_lenA,
    show k * N + (N * 2 + ((i : ℕ) * N + (c : ℕ))) - k * N = N * 2 + ((i : ℕ) * N + (c : ℕ)) by omega,
    List.getElem?_append_right (by rw [p_lenb]; omega), p_lenb,
    show N * 2 + ((i : ℕ) * N + (c : ℕ)) - N * 2 = (i : ℕ) * N + (c : ℕ) by omega,
    p_getElem?_flatten_ofFn _ (fun _ => by simp) i c c.2]
  simp

end

/-! ## The parser -/

/-- The number spelled by the `m`-th block of `s`. -/
def p_val (s : List Bool) (m : ℕ) : ℕ := natOfBits (p_blk s m)

/-- The sign symbol of the `m`-th block of `s`. -/
def p_sgn (s : List Bool) (m : ℕ) : Bool := (p_blk s m).headD false

/-- The magnitude written in the `m`-th block of `s` after its sign symbol. -/
def p_mag (s : List Bool) (m : ℕ) : ℕ := natOfBits (p_blk s m).tail

/-- The integer written in the `m`-th block of `s` (sign symbol, then magnitude). -/
def p_int (s : List Bool) (m : ℕ) : ℤ := if p_sgn s m = true then -(p_mag s m : ℤ) else (p_mag s m : ℤ)

def p_kP (s : List Bool) : ℕ := max 1 (min (p_val s 0) s.length)
def p_NP (s : List Bool) : ℕ := max 1 (min (p_val s 1) s.length)
def p_qP (s : List Bool) : ℕ := max 1 (p_val s 2)

def p_mat (s : List Bool) (N k q : ℕ) : Matrix (Fin N) (Fin k) (ZMod q) :=
  Matrix.of fun i r => ((p_val s (3 + r * N + i) : ℕ) : ZMod q)

/-- The residue of `b_i` with `P` digits: `num · 2^P / den`, by natural division. -/
def p_res (s : List Bool) (N k P : ℕ) : Fin N → ZMod (2 ^ P) := fun i =>
  ((p_mag s (3 + k * N + 2 * (i : ℕ)) * 2 ^ P / p_val s (3 + k * N + 2 * (i : ℕ) + 1) : ℕ) : ZMod (2 ^ P))

def p_zG (s : List Bool) (N k : ℕ) : Fin N → RatVector N := fun i l =>
  ((p_int s (3 + k * N + N * 2 + ((i : ℕ) * N + l)) : ℤ) : ℚ)

def p_body3 (s : List Bool) (N k q P : ℕ) : Samples (ZMod q) (ZMod (2 ^ P)) N k × (Fin N → RatVector N) :=
  ((p_mat s N k q, p_res s N k P), p_zG s N k)

/-- The parser: reader G's word to the frozen decoder's input, with `P = |w|` digits. -/
def p_parse (s : List Bool) : {x : C3.InputC // 1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ 1 ≤ x.2.2.1} :=
  ⟨⟨p_NP s, p_kP s, p_qP s, s.length, p_body3 s (p_NP s) (p_kP s) (p_qP s) s.length⟩,
    le_max_left _ _, le_max_left _ _, le_max_left _ _⟩

/-! ## Correctness on reader G's words -/

/-- The residue of a nonnegative rational with `P` digits, by natural division. -/
theorem p_floor_eq (r : ℚ) (hr : 0 ≤ r) (P : ℕ) : ⌊r * 2 ^ P⌋.toNat = r.num.natAbs * 2 ^ P / r.den := by
  have hnum : 0 ≤ r.num := Rat.num_nonneg.2 hr
  have hnd : ((r.num : ℚ)) / ((r.den : ℕ) : ℚ) = r := Rat.num_div_den r
  have habs : ((r.num.natAbs : ℕ) : ℚ) = (r.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum]
  have key : r * 2 ^ P = ((r.num.natAbs * 2 ^ P : ℕ) : ℚ) / ((r.den : ℕ) : ℚ) :=
    calc r * 2 ^ P = ((r.num : ℚ) / ((r.den : ℕ) : ℚ)) * 2 ^ P := by rw [hnd]
      _ = ((r.num : ℚ) * 2 ^ P) / ((r.den : ℕ) : ℚ) := by ring
      _ = ((r.num.natAbs * 2 ^ P : ℕ) : ℚ) / ((r.den : ℕ) : ℚ) := by
          push_cast [habs]
          ring
  have hdiv : ((r.num.natAbs * 2 ^ P : ℕ) : ℤ) / ((r.den : ℕ) : ℤ)
      = ((r.num.natAbs * 2 ^ P / r.den : ℕ) : ℤ) := Int.ofNat_ediv_ofNat
  rw [key, Int.floor_div_natCast, Int.floor_natCast, hdiv, Int.toNat_natCast]

theorem p_val_blk (s : List Bool) (m n : ℕ) (h : p_blk s m = n.bits) : p_val s m = n := by
  rw [p_val, h, natOfBits_bits]

theorem p_mag_blk (s : List Bool) (m : ℕ) (a : Bool) (n : ℕ) (h : p_blk s m = a :: n.bits) :
    p_mag s m = n := by rw [p_mag, h, List.tail_cons, natOfBits_bits]

theorem p_int_blk (s : List Bool) (m : ℕ) (w : ℤ)
    (h : p_blk s m = decide (w < 0) :: w.natAbs.bits) : p_int s m = w := by
  rw [p_int, p_sgn, p_mag, h]
  simp only [List.headD_cons, List.tail_cons, natOfBits_bits]
  by_cases hw : w < 0
  · rw [if_pos (by simpa using hw), Int.ofNat_natAbs_of_nonpos hw.le, neg_neg]
  · rw [if_neg (by simpa using hw), Int.natAbs_of_nonneg (not_lt.1 hw)]

theorem p_parse_input {k N q : ℕ} (A : Fin k → Fin N → Fin q) (b : Fin N → ℚ) (z : Fin N → Fin N → ℤ)
    (hk : 1 ≤ k) (hN : 1 ≤ N) (hq : 2 ≤ q) (hb : ∀ i, 0 ≤ b i) :
    (p_parse (encInput k N q A b z)).1 =
      ⟨N, k, q, (encInput k N q A b z).length,
        (samplesG (encInput k N q A b z).length A b, zQ z)⟩ := by
  have : NeZero q := ⟨by omega⟩
  set S := encInput k N q A b z with hSdef
  have hS : S = (p_L A b z).flatMap p_enc := p_encInput_eq A b z
  have hle : (p_L A b z).length ≤ S.length := by
    rw [hS]; exact p_length_flatMap p_enc (fun x => by rw [p_length_enc]; omega) _
  have hL := p_length_L A b z
  have hkN : k ≤ k * N := Nat.le_mul_of_pos_right _ hN
  have hNN : N ≤ N * 2 := by omega
  have hkS : k ≤ S.length := by omega
  have hNS : N ≤ S.length := by omega
  have blk : ∀ m x, (p_L A b z)[m]? = some x → p_blk S m = x := fun m x h => by
    have e := p_blk_of (p_L A b z) [] m x h
    rwa [List.append_nil, ← hS] at e
  have v0 : p_val S 0 = k := p_val_blk _ _ _ (blk 0 _ (p_L_k A b z))
  have v1 : p_val S 1 = N := p_val_blk _ _ _ (blk 1 _ (p_L_N A b z))
  have v2 : p_val S 2 = q := p_val_blk _ _ _ (blk 2 _ (p_L_q A b z))
  have hkP : p_kP S = k := by rw [p_kP, v0]; omega
  have hNP : p_NP S = N := by rw [p_NP, v1]; omega
  have hqP : p_qP S = q := by rw [p_qP, v2]; omega
  have hbody : p_body3 S N k q S.length = (samplesG S.length A b, zQ z) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · ext i r
      simp only [p_body3, p_mat, samplesG, Matrix.of_apply]
      rw [p_val_blk _ _ _ (blk _ _ (p_L_A A b z r i))]
    · funext i
      simp only [p_body3, p_res, samplesG]
      rw [p_mag_blk _ _ _ _ (blk _ _ (p_L_bnum A b z i)),
        p_val_blk _ _ _ (blk _ _ (p_L_bden A b z i)), ← p_floor_eq (b i) (hb i) S.length]
    · funext i l
      simp only [p_body3, p_zG, zQ]
      rw [p_int_blk _ _ _ (blk _ _ (p_L_z A b z i l))]
  generalize S = S' at hNP hkP hqP hbody
  show (⟨p_NP S', p_kP S', p_qP S', S'.length, p_body3 S' (p_NP S') (p_kP S') (p_qP S') S'.length⟩ :
    C3.InputC) = _
  rw [hNP, hkP, hqP, hbody]

/-! ## Polynomial time -/

section
variable {Γ : Ctx} {s : Γ.ι → List Bool}

theorem p_poly_len (hs : Poly Γ s) : Poly Γ fun i => p_len (s i) :=
  (Poly.list_range hs.un_length).list_findIdx
    (hs.weaken.list_getD ((QL.Poly.const 2).nat_mul Poly.var) (QL.Poly.const false))

theorem p_un_len (hs : Poly Γ s) : PolyU Γ fun i => p_len (s i) :=
  (Poly.list_range hs.un_length).un_findIdx
    (hs.weaken.list_getD ((QL.Poly.const 2).nat_mul Poly.var) (QL.Poly.const false))

theorem p_poly_body (hs : Poly Γ s) : Poly Γ fun i => p_body (s i) :=
  (Poly.list_range (p_un_len hs)).list_map
    (hs.weaken.list_getD (((QL.Poly.const 2).nat_mul Poly.var).nat_add (QL.Poly.const 1)) (QL.Poly.const false))

theorem p_poly_skip (hs : Poly Γ s) : Poly Γ fun i => p_skip (s i) :=
  Poly.list_drop (((QL.Poly.const 2).nat_mul (p_poly_len hs)).nat_add (QL.Poly.const 2)) hs

theorem p_skip_sublist (j : ℕ) (s : List Bool) : (p_skip^[j] s).Sublist s := by
  induction j with
  | zero => exact List.Sublist.refl _
  | succ j ih => rw [Function.iterate_succ_apply']; exact (List.drop_sublist _ _).trans ih

theorem p_poly_tails (hs : Poly Γ s) : Poly Γ fun i => p_tails (s i) :=
  Poly.list_iterate (f := fun _ => p_skip) hs.un_length hs (p_poly_skip Poly.var)
    ((Small.sublist hs).mono fun i _x ⟨j, _, e⟩ => e ▸ p_skip_sublist j (s i))

theorem p_poly_blk {m : Γ.ι → ℕ} (hs : Poly Γ s) (hm : Poly Γ m) : Poly Γ fun i => p_blk (s i) (m i) :=
  p_poly_body ((p_poly_tails hs).list_getD hm Poly.nil)

theorem p_poly_val {m : Γ.ι → ℕ} (hs : Poly Γ s) (hm : Poly Γ m) : Poly Γ fun i => p_val (s i) (m i) :=
  (p_poly_blk hs hm).nat_ofBits

theorem p_poly_mag {m : Γ.ι → ℕ} (hs : Poly Γ s) (hm : Poly Γ m) : Poly Γ fun i => p_mag (s i) (m i) :=
  (p_poly_blk hs hm).list_tail.nat_ofBits

theorem p_poly_sgn {m : Γ.ι → ℕ} (hs : Poly Γ s) (hm : Poly Γ m) : Poly Γ fun i => p_sgn (s i) (m i) :=
  (p_poly_blk hs hm).list_headD (QL.Poly.const false)

theorem p_poly_int {m : Γ.ι → ℕ} (hs : Poly Γ s) (hm : Poly Γ m) : Poly Γ fun i => p_int (s i) (m i) :=
  Poly.ite' (p_poly_sgn hs hm).eq_true (p_poly_mag hs hm).int_natCast.int_neg
    (p_poly_mag hs hm).int_natCast

theorem p_un_one : PolyU Γ fun _ => 1 := QL.Poly.const _

theorem p_un_kP (hs : Poly Γ s) : PolyU Γ fun i => p_kP (s i) :=
  Poly.un_max p_un_one (Poly.un_min_right (p_poly_val hs (QL.Poly.const 0)) hs.un_length)

theorem p_un_NP (hs : Poly Γ s) : PolyU Γ fun i => p_NP (s i) :=
  Poly.un_max p_un_one (Poly.un_min_right (p_poly_val hs (QL.Poly.const 1)) hs.un_length)

theorem p_poly_qP (hs : Poly Γ s) : Poly Γ fun i => p_qP (s i) :=
  (QL.Poly.const 1).nat_max (p_poly_val hs (QL.Poly.const 2))

theorem p_poly_body3 (hs : Poly Γ s) :
    Poly Γ fun i => p_body3 (s i) (p_NP (s i)) (p_kP (s i)) (p_qP (s i)) (s i).length := by
  have hN := p_un_NP hs
  have hk := p_un_kP hs
  have hq := p_poly_qP hs
  have hP := hs.un_length
  have hNb := hN.toPoly
  have hkb := hk.toPoly
  have hA : Poly Γ fun i => p_mat (s i) (p_NP (s i)) (p_kP (s i)) (p_qP (s i)) := by
    refine Poly.of_enc (a := fun i => fun (x : Fin (p_NP (s i))) (y : Fin (p_kP (s i))) =>
      ((p_val (s i) (3 + y * p_NP (s i) + x) : ℕ) : ZMod (p_qP (s i)))) ?_ fun _ => rfl
    refine Poly.lam (PolyEnum.fin hN) ?_
    refine Poly.lam (PolyEnum.fin hk.weaken) ?_
    exact Poly.zmod_natCast hq.weaken.weaken (p_poly_val hs.weaken.weaken
      (((QL.Poly.const 3).nat_add (Poly.var.fin_val.nat_mul hNb.weaken.weaken)).nat_add
        Poly.var.weaken.fin_val))
  have hb : Poly Γ fun i => p_res (s i) (p_NP (s i)) (p_kP (s i)) (s i).length := by
    refine Poly.lam (PolyEnum.fin hN) ?_
    refine Poly.zmod_natCast ((QL.Poly.const 2).nat_pow hP).weaken ?_
    exact ((p_poly_mag hs.weaken (((QL.Poly.const 3).nat_add (hkb.weaken.nat_mul hNb.weaken)).nat_add
        ((QL.Poly.const 2).nat_mul Poly.var.fin_val))).nat_mul
      ((QL.Poly.const 2).nat_pow hP).weaken).nat_div
      (p_poly_val hs.weaken ((((QL.Poly.const 3).nat_add (hkb.weaken.nat_mul hNb.weaken)).nat_add
        ((QL.Poly.const 2).nat_mul Poly.var.fin_val)).nat_add (QL.Poly.const 1)))
  have hz : Poly Γ fun i => p_zG (s i) (p_NP (s i)) (p_kP (s i)) := by
    refine Poly.lam (PolyEnum.fin hN) ?_
    refine Poly.lam (PolyEnum.fin hN.weaken) ?_
    refine (p_poly_int hs.weaken.weaken ?_).rat_intCast
    exact ((((QL.Poly.const 3).nat_add (hkb.weaken.weaken.nat_mul hNb.weaken.weaken)).nat_add
      (hNb.weaken.weaken.nat_mul (QL.Poly.const 2))).nat_add
      ((Poly.var.weaken.fin_val.nat_mul hNb.weaken.weaken).nat_add Poly.var.fin_val))
  exact ((hA.mk hb).mk hz).congr fun _ => rfl

theorem p_poly_parse : Poly (.given fun s : List Bool => s) fun s => (p_parse s).1.2.2.2.2 :=
  (p_poly_body3 Poly.given).of_enc fun _ => rfl

theorem p_poly_encNat {n : Γ.ι → ℕ} (h : Poly Γ n) : Poly Γ fun i => encNat (n i) :=
  ((h.nat_bits.list_flatMap (f := fun _ b => [false, b])
    (Poly.cons (QL.Poly.const false) (Poly.cons Poly.var Poly.nil))).list_append
      (QL.Poly.const [true, false])).congr fun i => by simp only [p_encNat_eq, p_enc]

theorem p_poly_encSecretZ {k q : Γ.ι → ℕ} {v : ∀ i, Fin (k i) → ZMod (q i)} (hv : Poly Γ v) :
    Poly Γ fun i => encSecretZ (v i) :=
  ((Poly.fun_map (φ := fun _ x => encNat x.val) hv (p_poly_encNat Poly.var.zmod_val)).ofFn_fun.list_flatten).congr
    fun i => by simp only [encSecretZ, p_flatMap_finRange, Function.comp_def]

end

end P

theorem fp_readerG (secret : C3.SecretFn) (hsec : C3.SecretFP secret) :
    ∃ F : List Bool → List Bool, FP (fun s : List Bool => s) F ∧
      ∀ (k N q : ℕ) (A : Fin k → Fin N → Fin q) (b : Fin N → ℚ) (z : Fin N → Fin N → ℤ),
        1 ≤ k → 1 ≤ N → 2 ≤ q → (∀ i, 0 ≤ b i) →
        F (ReaderLat3G.encInput k N q A b z) =
          encSecretZ (secret (samplesG (ReaderLat3G.encInput k N q A b z).length A b, zQ z)) := by
  have hpoly : Poly (.given fun s : List Bool => s) fun s => secret (p_parse s).1.2.2.2.2 :=
    (FP.poly hsec).le (Poly.le_given p_poly_parse)
  refine ⟨fun s => encSecretZ (secret (p_parse s).1.2.2.2.2), (p_poly_encSecretZ hpoly).fp, ?_⟩
  intro k N q A b z hk hN hq hb
  let G : C3.InputC → List Bool := fun x => encSecretZ (secret x.2.2.2.2)
  show G (p_parse (ReaderLat3G.encInput k N q A b z)).1 =
    G ⟨N, k, q, (ReaderLat3G.encInput k N q A b z).length,
      (samplesG (ReaderLat3G.encInput k N q A b z).length A b, zQ z)⟩
  rw [p_parse_input A b z hk hN hq hb]

end G3

#print axioms G3.fp_readerG
