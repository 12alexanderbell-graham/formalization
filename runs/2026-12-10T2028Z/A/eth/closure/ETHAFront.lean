import Closure.StackMachineG
import Closure.ETHABBits
import Readings.ETHA
import Readings.ETHC

/-!
# Reader A's ETH encoding to reader C's encoding (run 2026-12-10T2028Z, project eth)

`tmA_outputs`: the stack machine `tmA` (over `ReaderETHA.Sym ⊕ Bool`, 6 stacks) maps reader A's
word `ReaderETHA.encode n L` (6 symbols, `n` in binary) to reader C's Bool word
`ReaderETHC.encInst (toC n L)` within `100 (n + |w| + 1)²` steps.

Stacks: 0 input, 1 `R` (the output, reversed), 2 `W` (`Nat.size n` width tokens), 3 `T` (temp),
4 the header bits (most significant on top), 5 output.
* `H`: copy the header bits of `n` onto stack 4 (so the MSB ends on top) and one token per bit on `W`.
* `Bt`/`Dbl`/`Back`: binary to unary on `R` by doubling, MSB first: for a bit `b`, `T := b` tokens,
  `Dbl` moves the `v` tokens of `R` to `T` twice each, `Back` moves `T` back to `R` (now `2v + b`).
  Then `R := false :: 1ⁿ` (reader C's unary header, reversed).
* `Cl`/`Ix`/`IxW`/`Pad`/`Rst`: each literal writes `true, sign`, copies its index bits counting them
  against `W` (moving tokens to `T`), pads with zeros for the remaining tokens of `W`, then moves `T`
  back to `W`. A clause end writes `false`.
* `Fl`: reverse `R` onto the output; `ClrW`: empty `W`; halt.
-/

namespace ETHAFront
open Turing StackMachineG

instance : Fintype ReaderETHA.Sym :=
  ⟨{.b0, .b1, .posLit, .negLit, .endLit, .endClause}, by intro x; cases x <;> simp⟩

abbrev G := ReaderETHA.Sym ⊕ Bool

def toLit {n : ℕ} (l : ReaderETHA.Literal n) : ReaderETHC.Lit n := ⟨l.1, l.2⟩

def toC (n : ℕ) (L : List (List (ReaderETHA.Literal n))) : ReaderETHC.Inst :=
  ⟨n, L.map (List.map toLit)⟩

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open ReaderETHA (Sym)

/-- Machine states. -/
inductive St
  | H | Bt | Dbl | Back | Cl | Ix | IxW | Pad | Rst | Fl | ClrW
  deriving DecidableEq

instance : Fintype St :=
  ⟨{.H, .Bt, .Dbl, .Back, .Cl, .Ix, .IxW, .Pad, .Rst, .Fl, .ClrW}, by intro x; cases x <;> simp⟩

@[simp] def spec : Spec (Fin 6) St G where
  rd q := match q with
    | .H => some 0
    | .Bt => some 4
    | .Dbl => some 1
    | .Back => some 3
    | .Cl => some 0
    | .Ix => some 0
    | .IxW => some 2
    | .Pad => some 2
    | .Rst => some 3
    | .Fl => some 1
    | .ClrW => some 2
  δ q o := match q, o with
    | .H, some (.inl .b0) => some (.H, ![[], [], [.inr true], [], [.inr false], []])
    | .H, some (.inl .b1) => some (.H, ![[], [], [.inr true], [], [.inr true], []])
    | .H, some (.inl .endLit) => some (.Bt, ![[], [], [], [], [], []])
    | .H, _ => none
    | .Bt, some (.inr true) => some (.Dbl, ![[], [], [], [.inr true], [], []])
    | .Bt, some (.inr false) => some (.Dbl, ![[], [], [], [], [], []])
    | .Bt, none => some (.Cl, ![[], [.inr false], [], [], [], []])
    | .Bt, _ => none
    | .Dbl, some _ => some (.Dbl, ![[], [], [], [.inr true, .inr true], [], []])
    | .Dbl, none => some (.Back, ![[], [], [], [], [], []])
    | .Back, some _ => some (.Back, ![[], [.inr true], [], [], [], []])
    | .Back, none => some (.Bt, ![[], [], [], [], [], []])
    | .Cl, some (.inl .posLit) => some (.Ix, ![[], [.inr true, .inr true], [], [], [], []])
    | .Cl, some (.inl .negLit) => some (.Ix, ![[], [.inr false, .inr true], [], [], [], []])
    | .Cl, some (.inl .endClause) => some (.Cl, ![[], [.inr false], [], [], [], []])
    | .Cl, none => some (.Fl, ![[], [], [], [], [], []])
    | .Cl, _ => none
    | .Ix, some (.inl .b0) => some (.IxW, ![[], [.inr false], [], [], [], []])
    | .Ix, some (.inl .b1) => some (.IxW, ![[], [.inr true], [], [], [], []])
    | .Ix, some (.inl .endLit) => some (.Pad, ![[], [], [], [], [], []])
    | .Ix, _ => none
    | .IxW, some _ => some (.Ix, ![[], [], [], [.inr true], [], []])
    | .IxW, none => none
    | .Pad, some _ => some (.Pad, ![[], [.inr false], [], [.inr true], [], []])
    | .Pad, none => some (.Rst, ![[], [], [], [], [], []])
    | .Rst, some _ => some (.Rst, ![[], [], [.inr true], [], [], []])
    | .Rst, none => some (.Cl, ![[], [], [], [], [], []])
    | .Fl, some x => some (.Fl, ![[], [], [], [], [], [x]])
    | .Fl, none => some (.ClrW, ![[], [], [], [], [], []])
    | .ClrW, some _ => some (.ClrW, ![[], [], [], [], [], []])
    | .ClrW, none => none

/-- A bit as reader A's symbol. -/
@[simp] def sb (b : Bool) : Sym := if b then .b1 else .b0

/-- The token on `W`, `T`, and the unary ones on `R`. -/
local notation "tk" => (Sum.inr true : G)

theorem rep_cons (m : ℕ) (x : G) (l : List G) :
    List.replicate m x ++ x :: l = List.replicate (m + 1) x ++ l := by
  rw [List.replicate_succ', List.append_assoc, List.singleton_append]

/-! ## Header -/

theorem hdr_loop : ∀ (bs : List Bool) (rest W B : List G),
    Runs spec (.run .H ![bs.map (fun b => Sum.inl (sb b)) ++ Sum.inl Sym.endLit :: rest, [], W, [], B, []])
      (.run .Bt ![rest, [], List.replicate bs.length tk ++ W, [], bs.reverse.map Sum.inr ++ B, []])
      (bs.length + 1)
  | [], rest, W, B => by smg_step
  | b :: bs, rest, W, B => by
    have h1 : Runs spec
        (.run .H ![(b :: bs).map (fun b => Sum.inl (sb b)) ++ Sum.inl Sym.endLit :: rest, [], W, [], B, []])
        (.run .H ![bs.map (fun b => Sum.inl (sb b)) ++ Sum.inl Sym.endLit :: rest, [], tk :: W, [],
          Sum.inr b :: B, []]) 1 := by
      cases b <;> smg_step
    have h2 := hdr_loop bs rest (tk :: W) (Sum.inr b :: B)
    have e1 : List.replicate bs.length tk ++ tk :: W = List.replicate (b :: bs).length tk ++ W := by
      rw [rep_cons]; rfl
    have e2 : bs.reverse.map Sum.inr ++ Sum.inr b :: B = (b :: bs).reverse.map Sum.inr ++ B := by simp
    rw [e1, e2] at h2
    exact (h1.trans h2).cast (by simp only [List.length_cons]; omega)

/-! ## Binary to unary -/

theorem dbl_loop : ∀ (v : ℕ) (In W T B : List G),
    Runs spec (.run .Dbl ![In, List.replicate v tk, W, T, B, []])
      (.run .Back ![In, [], W, List.replicate (2 * v) tk ++ T, B, []]) (v + 1)
  | 0, In, W, T, B => by smg_step
  | v + 1, In, W, T, B => by
    have h1 : Runs spec (.run .Dbl ![In, List.replicate (v + 1) tk, W, T, B, []])
        (.run .Dbl ![In, List.replicate v tk, W, tk :: tk :: T, B, []]) 1 := by
      smg_step
    have h2 := dbl_loop v In W (tk :: tk :: T) B
    have e : List.replicate (2 * v) tk ++ tk :: tk :: T = List.replicate (2 * (v + 1)) tk ++ T := by
      rw [rep_cons, rep_cons]; congr 2
    rw [e] at h2
    exact (h1.trans h2).cast (by omega)

theorem back_loop : ∀ (m : ℕ) (In R W B : List G),
    Runs spec (.run .Back ![In, R, W, List.replicate m tk, B, []])
      (.run .Bt ![In, List.replicate m tk ++ R, W, [], B, []]) (m + 1)
  | 0, In, R, W, B => by smg_step
  | m + 1, In, R, W, B => by
    have h1 : Runs spec (.run .Back ![In, R, W, List.replicate (m + 1) tk, B, []])
        (.run .Back ![In, tk :: R, W, List.replicate m tk, B, []]) 1 := by
      smg_step
    have h2 := back_loop m In (tk :: R) W B
    rw [rep_cons] at h2
    exact (h1.trans h2).cast (by omega)

theorem bit_run (b : Bool) (v : ℕ) (In W B : List G) :
    Runs spec (.run .Bt ![In, List.replicate v tk, W, [], Sum.inr b :: B, []])
      (.run .Bt ![In, List.replicate (2 * v + b.toNat) tk, W, [], B, []]) (3 * v + b.toNat + 3) := by
  have h1 : Runs spec (.run .Bt ![In, List.replicate v tk, W, [], Sum.inr b :: B, []])
      (.run .Dbl ![In, List.replicate v tk, W, List.replicate b.toNat tk, B, []]) 1 := by
    cases b <;> smg_step
  have h2 := dbl_loop v In W (List.replicate b.toNat tk) B
  have h3 := back_loop (2 * v + b.toNat) In [] W B
  rw [← List.replicate_add] at h2
  rw [List.append_nil] at h3
  exact ((h1.trans h2).trans h3).cast (by omega)

/-- The value of an MSB-first bit list read onto `v`. -/
def fv (v : ℕ) (l : List Bool) : ℕ := l.foldl (fun v b => 2 * v + b.toNat) v

theorem fv_ge : ∀ (l : List Bool) (v : ℕ), v ≤ fv v l
  | [], v => le_rfl
  | b :: l, v => by
    have := fv_ge l (2 * v + b.toNat)
    show v ≤ fv (2 * v + b.toNat) l
    omega

theorem bits_loop : ∀ (l : List Bool) (v : ℕ) (In W : List G), ∃ t ≤ l.length * (3 * fv v l + 3),
    Runs spec (.run .Bt ![In, List.replicate v tk, W, [], l.map Sum.inr, []])
      (.run .Bt ![In, List.replicate (fv v l) tk, W, [], [], []]) t
  | [], v, In, W => ⟨0, Nat.zero_le _, Runs.refl _ _⟩
  | b :: l, v, In, W => by
    have h1 := bit_run b v In W (l.map Sum.inr)
    obtain ⟨t, ht, h2⟩ := bits_loop l (2 * v + b.toNat) In W
    refine ⟨_, ?_, h1.trans h2⟩
    have hf : fv v (b :: l) = fv (2 * v + b.toNat) l := rfl
    have hg := fv_ge l (2 * v + b.toNat)
    rw [hf, List.length_cons]
    nlinarith

/-- The value of an LSB-first bit list. -/
def val : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * val l

theorem fv_rev : ∀ bs : List Bool, fv 0 bs.reverse = val bs
  | [] => rfl
  | b :: bs => by
    have ih := fv_rev bs
    unfold fv at ih ⊢
    rw [List.reverse_cons, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, val]
    omega

theorem val_bits (n : ℕ) : val (Nat.bits n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [val]
    · rw [ETHABBits.bits_pos n hn, val, ih (n / 2) (Nat.div_lt_self hn (by norm_num))]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.testBit_zero, h] <;> omega

/-! ## Literals -/

theorem ix_loop : ∀ (bs : List Bool) (k j : ℕ) (rest R : List G),
    Runs spec (.run .Ix ![bs.map (fun b => Sum.inl (sb b)) ++ rest, R,
        List.replicate (bs.length + k) tk, List.replicate j tk, [], []])
      (.run .Ix ![rest, bs.reverse.map Sum.inr ++ R, List.replicate k tk,
        List.replicate (j + bs.length) tk, [], []]) (2 * bs.length)
  | [], k, j, rest, R => by simpa using Runs.refl spec _
  | b :: bs, k, j, rest, R => by
    have e0 : (b :: bs).length + k = (bs.length + k) + 1 := by simp only [List.length_cons]; omega
    have h1 : Runs spec (.run .Ix ![(b :: bs).map (fun b => Sum.inl (sb b)) ++ rest, R,
        List.replicate ((bs.length + k) + 1) tk, List.replicate j tk, [], []])
        (.run .IxW ![bs.map (fun b => Sum.inl (sb b)) ++ rest, Sum.inr b :: R,
        List.replicate ((bs.length + k) + 1) tk, List.replicate j tk, [], []]) 1 := by
      cases b <;> smg_step
    have h2 : Runs spec (.run .IxW ![bs.map (fun b => Sum.inl (sb b)) ++ rest, Sum.inr b :: R,
        List.replicate ((bs.length + k) + 1) tk, List.replicate j tk, [], []])
        (.run .Ix ![bs.map (fun b => Sum.inl (sb b)) ++ rest, Sum.inr b :: R,
        List.replicate (bs.length + k) tk, List.replicate (j + 1) tk, [], []]) 1 := by
      smg_step
    have h3 := ix_loop bs k (j + 1) rest (Sum.inr b :: R)
    have e1 : bs.reverse.map Sum.inr ++ Sum.inr b :: R = (b :: bs).reverse.map Sum.inr ++ R := by simp
    have e2 : j + 1 + bs.length = j + (b :: bs).length := by simp only [List.length_cons]; omega
    rw [e1, e2] at h3
    rw [e0]
    exact ((h1.trans h2).trans h3).cast (by simp only [List.length_cons]; omega)

theorem pad_loop : ∀ (k j : ℕ) (In R : List G),
    Runs spec (.run .Pad ![In, R, List.replicate k tk, List.replicate j tk, [], []])
      (.run .Rst ![In, List.replicate k (Sum.inr false) ++ R, [], List.replicate (j + k) tk, [], []])
      (k + 1)
  | 0, j, In, R => by smg_step
  | k + 1, j, In, R => by
    have h1 : Runs spec (.run .Pad ![In, R, List.replicate (k + 1) tk, List.replicate j tk, [], []])
        (.run .Pad ![In, Sum.inr false :: R, List.replicate k tk, List.replicate (j + 1) tk, [], []]) 1 := by
      smg_step
    have h2 := pad_loop k (j + 1) In (Sum.inr false :: R)
    rw [rep_cons, show j + 1 + k = j + (k + 1) by omega] at h2
    exact (h1.trans h2).cast (by omega)

theorem rst_loop : ∀ (m : ℕ) (In R W : List G),
    Runs spec (.run .Rst ![In, R, W, List.replicate m tk, [], []])
      (.run .Cl ![In, R, List.replicate m tk ++ W, [], [], []]) (m + 1)
  | 0, In, R, W => by smg_step
  | m + 1, In, R, W => by
    have h1 : Runs spec (.run .Rst ![In, R, W, List.replicate (m + 1) tk, [], []])
        (.run .Rst ![In, R, tk :: W, List.replicate m tk, [], []]) 1 := by
      smg_step
    have h2 := rst_loop m In R (tk :: W)
    rw [rep_cons] at h2
    exact (h1.trans h2).cast (by omega)

theorem lit_core (p : Bool) (bs : List Bool) (k : ℕ) (rest R : List G) :
    Runs spec (.run .Cl ![Sum.inl (if p then Sym.posLit else Sym.negLit) ::
        (bs.map (fun b => Sum.inl (sb b)) ++ Sum.inl Sym.endLit :: rest), R,
        List.replicate (bs.length + k) tk, [], [], []])
      (.run .Cl ![rest, List.replicate k (Sum.inr false) ++
        (bs.reverse.map Sum.inr ++ (Sum.inr p :: Sum.inr true :: R)),
        List.replicate (bs.length + k) tk, [], [], []])
      (2 * bs.length + k + (bs.length + k) + 4) := by
  have h1 : Runs spec (.run .Cl ![Sum.inl (if p then Sym.posLit else Sym.negLit) ::
        (bs.map (fun b => Sum.inl (sb b)) ++ Sum.inl Sym.endLit :: rest), R,
        List.replicate (bs.length + k) tk, [], [], []])
      (.run .Ix ![bs.map (fun b => Sum.inl (sb b)) ++ Sum.inl Sym.endLit :: rest,
        Sum.inr p :: Sum.inr true :: R, List.replicate (bs.length + k) tk, [], [], []]) 1 := by
    cases p <;> smg_step
  have h2 := ix_loop bs k 0 (Sum.inl Sym.endLit :: rest) (Sum.inr p :: Sum.inr true :: R)
  rw [List.replicate_zero, Nat.zero_add] at h2
  have h3 : Runs spec (.run .Ix ![Sum.inl Sym.endLit :: rest,
        bs.reverse.map Sum.inr ++ Sum.inr p :: Sum.inr true :: R, List.replicate k tk,
        List.replicate bs.length tk, [], []])
      (.run .Pad ![rest, bs.reverse.map Sum.inr ++ Sum.inr p :: Sum.inr true :: R,
        List.replicate k tk, List.replicate bs.length tk, [], []]) 1 := by
    smg_step
  have h4 := pad_loop k bs.length rest (bs.reverse.map Sum.inr ++ Sum.inr p :: Sum.inr true :: R)
  have h5 := rst_loop (bs.length + k) rest
    (List.replicate k (Sum.inr false) ++ (bs.reverse.map Sum.inr ++ Sum.inr p :: Sum.inr true :: R)) []
  rw [List.append_nil] at h5
  exact ((((h1.trans h2).trans h3).trans h4).trans h5).cast (by omega)

theorem encNat_map (x : ℕ) :
    (ReaderETHA.encNat x).map Sum.inl = (Nat.bits x).map (fun b => (Sum.inl (sb b) : G)) := by
  simp only [ReaderETHA.encNat, List.map_map]
  rfl

variable {n : ℕ}

/-- `W` for the width `Nat.size n`. -/
abbrev Wn (n : ℕ) : List G := List.replicate (Nat.size n) tk

theorem lenA_lit (l : ReaderETHA.Literal n) :
    (ReaderETHA.encLit l).length = Nat.size l.1.val + 2 := by
  simp [ReaderETHA.encLit, ReaderETHA.encNat, ETHABBits.bits_length]

theorem lenC_lit (l : ReaderETHA.Literal n) :
    (ReaderETHC.encLit (toLit l)).length = Nat.size n + 2 := by
  simp [ReaderETHC.encLit, ReaderETHC.bitsFixed]

theorem lit_run (l : ReaderETHA.Literal n) (rest R : List G) :
    Runs spec (.run .Cl ![(ReaderETHA.encLit l).map Sum.inl ++ rest, R, Wn n, [], [], []])
      (.run .Cl ![rest, (ReaderETHC.encLit (toLit l)).reverse.map Sum.inr ++ R, Wn n, [], [], []])
      (Nat.size l.1.val + 2 * Nat.size n + 4) := by
  obtain ⟨i, p⟩ := l
  have hs : Nat.size i.val ≤ Nat.size n :=
    ETHABBits.size_le_of_lt (ETHABBits.lt_two_pow_size_of_lt i.isLt)
  have hw : (Nat.bits i.val).length + (Nat.size n - Nat.size i.val) = Nat.size n := by
    rw [ETHABBits.bits_length]; omega
  have h := lit_core p (Nat.bits i.val) (Nat.size n - Nat.size i.val) rest R
  rw [hw] at h
  have eA : (ReaderETHA.encLit (i, p)).map Sum.inl ++ rest =
      Sum.inl (if p then Sym.posLit else Sym.negLit) ::
        ((Nat.bits i.val).map (fun b => Sum.inl (sb b)) ++ Sum.inl Sym.endLit :: rest) := by
    simp only [ReaderETHA.encLit, List.map_cons, List.map_append, encNat_map, List.cons_append,
      List.append_assoc, List.map_nil, List.singleton_append, List.nil_append]
  have eC : (ReaderETHC.encLit (toLit (i, p))).reverse.map Sum.inr ++ R =
      List.replicate (Nat.size n - Nat.size i.val) (Sum.inr false) ++
        ((Nat.bits i.val).reverse.map Sum.inr ++ (Sum.inr p :: Sum.inr true :: R)) := by
    have hb := ETHABBits.bitsFixed_eq (Nat.size n) i.val (ETHABBits.lt_two_pow_size_of_lt i.isLt)
    simp [ReaderETHC.encLit, toLit, hb]
  rw [eA, eC]
  refine h.cast ?_
  rw [ETHABBits.bits_length]
  dsimp only
  omega

theorem lits_run : ∀ (c : List (ReaderETHA.Literal n)) (rest R : List G),
    ∃ t ≤ (c.flatMap ReaderETHA.encLit).length * (2 * Nat.size n + 4),
    Runs spec (.run .Cl ![(c.flatMap ReaderETHA.encLit).map Sum.inl ++ rest, R, Wn n, [], [], []])
      (.run .Cl ![rest, ((c.map toLit).flatMap ReaderETHC.encLit).reverse.map Sum.inr ++ R, Wn n,
        [], [], []]) t
  | [], rest, R => ⟨0, Nat.zero_le _, by simpa using Runs.refl spec _⟩
  | l :: c, rest, R => by
    have h1 := lit_run l ((c.flatMap ReaderETHA.encLit).map Sum.inl ++ rest) R
    obtain ⟨t, ht, h2⟩ := lits_run c rest ((ReaderETHC.encLit (toLit l)).reverse.map Sum.inr ++ R)
    have e1 : ((l :: c).flatMap ReaderETHA.encLit).map Sum.inl ++ rest =
        (ReaderETHA.encLit l).map Sum.inl ++ ((c.flatMap ReaderETHA.encLit).map Sum.inl ++ rest) := by
      simp
    have e2 : (((l :: c).map toLit).flatMap ReaderETHC.encLit).reverse.map Sum.inr ++ R =
        ((c.map toLit).flatMap ReaderETHC.encLit).reverse.map Sum.inr ++
          ((ReaderETHC.encLit (toLit l)).reverse.map Sum.inr ++ R) := by
      simp
    rw [e1, e2]
    refine ⟨_, ?_, h1.trans h2⟩
    rw [List.flatMap_cons, List.length_append, lenA_lit]
    nlinarith

theorem clause_run (c : List (ReaderETHA.Literal n)) (rest R : List G) :
    ∃ t ≤ (ReaderETHA.encClause c).length * (2 * Nat.size n + 4),
    Runs spec (.run .Cl ![(ReaderETHA.encClause c).map Sum.inl ++ rest, R, Wn n, [], [], []])
      (.run .Cl ![rest, (ReaderETHC.encClause (c.map toLit)).reverse.map Sum.inr ++ R, Wn n,
        [], [], []]) t := by
  obtain ⟨t, ht, h1⟩ := lits_run c (Sum.inl Sym.endClause :: rest) R
  have h2 : Runs spec (.run .Cl ![Sum.inl Sym.endClause :: rest,
        ((c.map toLit).flatMap ReaderETHC.encLit).reverse.map Sum.inr ++ R, Wn n, [], [], []])
      (.run .Cl ![rest, Sum.inr false ::
        (((c.map toLit).flatMap ReaderETHC.encLit).reverse.map Sum.inr ++ R), Wn n, [], [], []]) 1 := by
    smg_step
  have e1 : (ReaderETHA.encClause c).map Sum.inl ++ rest =
      (c.flatMap ReaderETHA.encLit).map Sum.inl ++ (Sum.inl Sym.endClause :: rest) := by
    simp [ReaderETHA.encClause]
  have e2 : (ReaderETHC.encClause (c.map toLit)).reverse.map Sum.inr ++ R =
      Sum.inr false :: (((c.map toLit).flatMap ReaderETHC.encLit).reverse.map Sum.inr ++ R) := by
    simp [ReaderETHC.encClause]
  rw [e1, e2]
  refine ⟨_, ?_, h1.trans h2⟩
  rw [ReaderETHA.encClause, List.length_append, List.length_singleton]
  nlinarith

theorem clauses_run : ∀ (L : List (List (ReaderETHA.Literal n))) (rest R : List G),
    ∃ t ≤ (L.flatMap ReaderETHA.encClause).length * (2 * Nat.size n + 4),
    Runs spec (.run .Cl ![(L.flatMap ReaderETHA.encClause).map Sum.inl ++ rest, R, Wn n, [], [], []])
      (.run .Cl ![rest, ((L.map (List.map toLit)).flatMap ReaderETHC.encClause).reverse.map Sum.inr ++ R,
        Wn n, [], [], []]) t
  | [], rest, R => ⟨0, Nat.zero_le _, by simpa using Runs.refl spec _⟩
  | c :: L, rest, R => by
    obtain ⟨t₁, ht₁, h1⟩ := clause_run c ((L.flatMap ReaderETHA.encClause).map Sum.inl ++ rest) R
    obtain ⟨t₂, ht₂, h2⟩ := clauses_run L rest
      ((ReaderETHC.encClause (c.map toLit)).reverse.map Sum.inr ++ R)
    have e1 : ((c :: L).flatMap ReaderETHA.encClause).map Sum.inl ++ rest =
        (ReaderETHA.encClause c).map Sum.inl ++
          ((L.flatMap ReaderETHA.encClause).map Sum.inl ++ rest) := by
      simp
    have e2 : (((c :: L).map (List.map toLit)).flatMap ReaderETHC.encClause).reverse.map Sum.inr ++ R =
        ((L.map (List.map toLit)).flatMap ReaderETHC.encClause).reverse.map Sum.inr ++
          ((ReaderETHC.encClause (c.map toLit)).reverse.map Sum.inr ++ R) := by
      simp
    rw [e1, e2]
    refine ⟨_, ?_, h1.trans h2⟩
    rw [List.flatMap_cons, List.length_append]
    nlinarith

/-! ## Output length -/

theorem lenC_lits : ∀ c : List (ReaderETHA.Literal n),
    ((c.map toLit).flatMap ReaderETHC.encLit).length ≤
      (c.flatMap ReaderETHA.encLit).length * (Nat.size n + 2)
  | [] => by simp
  | l :: c => by
    have := lenC_lits c
    simp only [List.map_cons, List.flatMap_cons, List.length_append, lenC_lit, lenA_lit]
    nlinarith

theorem lenC_clauses : ∀ L : List (List (ReaderETHA.Literal n)),
    ((L.map (List.map toLit)).flatMap ReaderETHC.encClause).length ≤
      (L.flatMap ReaderETHA.encClause).length * (Nat.size n + 2)
  | [] => by simp
  | c :: L => by
    have h1 := lenC_clauses L
    have h2 := lenC_lits c
    simp only [List.map_cons, List.flatMap_cons, List.length_append, ReaderETHC.encClause,
      ReaderETHA.encClause, List.length_singleton]
    nlinarith

/-! ## End: reverse `R` onto the output, clear `W` -/

theorem fl_loop : ∀ (R W O : List G),
    Runs spec (.run .Fl ![[], R, W, [], [], O]) (.run .ClrW ![[], [], W, [], [], R.reverse ++ O])
      (R.length + 1)
  | [], W, O => by smg_step
  | x :: R, W, O => by
    have h1 : Runs spec (.run .Fl ![[], x :: R, W, [], [], O]) (.run .Fl ![[], R, W, [], [], x :: O]) 1 := by
      smg_step
    have h2 := fl_loop R W (x :: O)
    have e : R.reverse ++ x :: O = (x :: R).reverse ++ O := by simp
    rw [e] at h2
    exact (h1.trans h2).cast (by simp only [List.length_cons]; omega)

theorem clr_loop : ∀ (W O : List G),
    Runs spec (.run .ClrW ![[], [], W, [], [], O]) (.done ![[], [], [], [], [], O]) (W.length + 1)
  | [], O => by smg_step
  | x :: W, O => by
    have h1 : Runs spec (.run .ClrW ![[], [], x :: W, [], [], O]) (.run .ClrW ![[], [], W, [], [], O]) 1 := by
      smg_step
    exact (h1.trans (clr_loop W O)).cast (by simp only [List.length_cons]; omega)

/-! ## Assembly -/

theorem main_run (n : ℕ) (L : List (List (ReaderETHA.Literal n))) :
    ∃ t ≤ 100 * (n + (ReaderETHA.encode n L).length + 1) ^ 2,
      Runs spec (.run .H ![(ReaderETHA.encode n L).map Sum.inl, [], [], [], [], []])
        (.done ![[], [], [], [], [], (ReaderETHC.encInst (toC n L)).map Sum.inr]) t := by
  set F := L.flatMap ReaderETHA.encClause with hF
  set s := Nat.size n with hs
  have eIn : (ReaderETHA.encode n L).map Sum.inl =
      (Nat.bits n).map (fun b => (Sum.inl (sb b) : G)) ++ Sum.inl Sym.endLit :: F.map Sum.inl := by
    simp only [ReaderETHA.encode, List.map_append, encNat_map, List.append_assoc, List.map_cons,
      List.map_nil, List.singleton_append, hF]
  have hN : (ReaderETHA.encode n L).length = s + 1 + F.length := by
    simp only [ReaderETHA.encode, ReaderETHA.encNat, List.length_append, List.length_map,
      ETHABBits.bits_length, List.length_singleton, hF, hs]
  rw [eIn]
  have h1 := hdr_loop (Nat.bits n) (F.map Sum.inl) [] []
  simp only [List.append_nil, ETHABBits.bits_length] at h1
  obtain ⟨t₂, ht₂, h2⟩ := bits_loop (Nat.bits n).reverse 0 (F.map Sum.inl) (List.replicate s tk)
  rw [fv_rev, val_bits, List.replicate_zero] at h2
  rw [fv_rev, val_bits, List.length_reverse, ETHABBits.bits_length] at ht₂
  have h3 : Runs spec (.run .Bt ![F.map Sum.inl, List.replicate n tk, List.replicate s tk, [], [], []])
      (.run .Cl ![F.map Sum.inl, Sum.inr false :: List.replicate n tk, List.replicate s tk, [], [], []])
      1 := by
    smg_step
  obtain ⟨t₄, ht₄, h4⟩ := clauses_run L [] (Sum.inr false :: List.replicate n tk)
  rw [List.append_nil, ← hF] at h4
  set C := (L.map (List.map toLit)).flatMap ReaderETHC.encClause with hC
  have h5 : Runs spec (.run .Cl ![[], C.reverse.map Sum.inr ++ Sum.inr false :: List.replicate n tk,
        Wn n, [], [], []])
      (.run .Fl ![[], C.reverse.map Sum.inr ++ Sum.inr false :: List.replicate n tk,
        Wn n, [], [], []]) 1 := by
    smg_step
  have h6 := fl_loop (C.reverse.map Sum.inr ++ Sum.inr false :: List.replicate n tk) (Wn n) []
  have h7 := clr_loop (Wn n) ((C.reverse.map Sum.inr ++ Sum.inr false :: List.replicate n tk).reverse ++ [])
  have eOut : (C.reverse.map Sum.inr ++ Sum.inr false :: List.replicate n tk).reverse ++ [] =
      (ReaderETHC.encInst (toC n L)).map Sum.inr := by
    simp [ReaderETHC.encInst, ReaderETHC.unary, toC, hC]
  rw [eOut] at h6 h7
  have hl : (C.reverse.map Sum.inr ++ Sum.inr false :: List.replicate n tk).length = C.length + n + 1 := by
    simp; omega
  rw [hl] at h6
  have hlen := lenC_clauses L
  rw [← hC, ← hF] at hlen
  rw [← hF] at ht₄
  refine ⟨_, ?_, ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7)⟩
  rw [hN]
  simp only [Wn, List.length_replicate]
  have hsN : s * n ≤ (s + 1 + F.length) * n := Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-! ## The machine -/

theorem upd0 (w : List G) :
    Function.update (fun _ => ([] : List G)) (0 : Fin 6) w = ![w, [], [], [], [], []] := by
  funext k; fin_cases k <;> rfl

theorem upd5 (w : List G) :
    Function.update (fun _ => ([] : List G)) (5 : Fin 6) w = ![[], [], [], [], [], w] := by
  funext k; fin_cases k <;> rfl

noncomputable abbrev tmA : FinTM2 := StackMachineG.tm spec .H 0 5

theorem tmA_outputs (n : ℕ) (L : List (List (ReaderETHA.Literal n))) :
    ∃ t ≤ 100 * (n + (ReaderETHA.encode n L).length + 1) ^ 2,
      Nonempty (TM2OutputsInTime tmA ((ReaderETHA.encode n L).map Sum.inl)
        (some ((ReaderETHC.encInst (toC n L)).map Sum.inr)) t) := by
  obtain ⟨t, ht, h⟩ := main_run n L
  have h' : Runs spec
      (.run .H (Function.update (fun _ => ([] : List G)) 0 ((ReaderETHA.encode n L).map Sum.inl)))
      (.done (Function.update (fun _ => ([] : List G)) 5 ((ReaderETHC.encInst (toC n L)).map Sum.inr)))
      t := by
    rw [upd0, upd5]; exact h
  exact ⟨t, ht, ⟨StackMachineG.outputs spec .H 0 5 _ _ t h'⟩⟩

end ETHAFront

#print axioms ETHAFront.tmA_outputs
