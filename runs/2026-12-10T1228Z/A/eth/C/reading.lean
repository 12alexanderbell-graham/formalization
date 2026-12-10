import Mathlib

/-!
Blind reading C for the run 2026-12-10T1228Z (project eth). Written from BRIEF.md and sources/excerpts.txt only.

Claims: `reading_eth_false` (negation of ETH), `reading_thm_2`, `reading_thm_1`. Everything else is a definition.
The comment block at the end lists every ambiguity and the choice made.
-/

namespace ReaderETHC

open Turing

/-- A literal over the variables `Fin n`: `pos = true` is `x_var`, `pos = false` is `¬x_var`. -/
structure Lit (n : ℕ) where
  var : Fin n
  pos : Bool
  deriving DecidableEq

/-- An input: `n` variables `Fin n` and a formula given as a LIST of clauses, each clause a LIST of
literals. The list order and the literal order inside a clause are part of the input and arbitrary;
`IsKCNF` says what the list must represent. -/
structure Inst where
  n : ℕ
  clauses : List (List (Lit n))

/-- `I` is a k-CNF: every clause lists no literal twice and has at most `k` literals, and no clause
occurs twice as a SET (no two list entries have the same `toFinset`). So the formula, as a set of
clauses, is exactly the set of `toFinset`s of the entries. -/
def IsKCNF (k : ℕ) (I : Inst) : Prop :=
  (∀ C ∈ I.clauses, C.Nodup ∧ C.length ≤ k) ∧ (I.clauses.map List.toFinset).Nodup

/-- "In which n variables occur": every variable `Fin I.n` occurs in some clause. -/
def AllOccur (I : Inst) : Prop :=
  ∀ v : Fin I.n, ∃ C ∈ I.clauses, ∃ l ∈ C, l.var = v

/-- An assignment `σ` satisfies the formula: every clause has a literal made true by `σ`. -/
def Sat (I : Inst) (σ : Fin I.n → Bool) : Prop :=
  ∀ C ∈ I.clauses, ∃ l ∈ C, σ l.var = l.pos

/-- The number of satisfying assignments of the `I.n` variables (assignments are total functions
`Fin I.n → Bool`, so the count is over all `2^n` of them, occurring or not). -/
noncomputable def countSat (I : Inst) : ℕ :=
  Nat.card {σ : Fin I.n → Bool // Sat I σ}

/-- Unary header: `n` ones then a zero. -/
def unary (n : ℕ) : List Bool := List.replicate n true ++ [false]

/-- The `w` low bits of `i`, least significant first, as a fixed-width binary string. -/
def bitsFixed (w i : ℕ) : List Bool := (List.range w).map (fun j => i.testBit j)

/-- A literal: a `true` continuation bit, the sign bit, then the index in `Nat.size n` bits. -/
def encLit {n : ℕ} (l : Lit n) : List Bool :=
  true :: l.pos :: bitsFixed (Nat.size n) l.var.val

/-- A clause: its literals, then a `false` terminator. Parsing is unambiguous. -/
def encClause {n : ℕ} (C : List (Lit n)) : List Bool :=
  C.flatMap encLit ++ [false]

/-- The input string: unary `n`, then all clauses in list order. -/
def encInst (I : Inst) : List Bool :=
  unary I.n ++ I.clauses.flatMap encClause

/-- Output of the counting problems: the count in `I.n + 1` bits, least significant first
(the count is at most `2^n`, so this width always suffices). -/
def encOut (I : Inst) (c : ℕ) : List Bool :=
  bitsFixed (I.n + 1) c

/-- Output of the decision problem (3-SAT): one bit, satisfiable or not. -/
noncomputable def encDec (I : Inst) : List Bool :=
  [decide (0 < countSat I)]

/-- Machine `tm` (Mathlib's multi-stack `TM2`), with input/output alphabets identified with `Bool`
by `eIn`/`eOut`, started on the string `s` (on stack `k₀`) halts with output `o` (on stack `k₁`)
within `t` steps. Time is the number of `TM2` steps. -/
def HaltsWithOutput (tm : FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)
    (s o : List Bool) (t : ℕ) : Prop :=
  Nonempty (TM2OutputsInTime tm (List.map eIn.symm s) (some (List.map eOut.symm o)) t)

/-- The exponent of display (1): `min{k²·n·log log n/√(log n), k·m/√(log m)}`, with `log = log₂`.
Junk values are handled as follows (see the comment block): the first term is `0` when `n ≤ 1`
(there the input is bounded, so any constant is enough); when `m ≤ 1` the second term is omitted
(the true value is +∞, a division by `log 1 = 0`), so only the first term remains. -/
noncomputable def expo (k n m : ℕ) : ℝ :=
  let a : ℝ :=
    if 2 ≤ n then
      (k : ℝ) ^ 2 * n * Real.logb 2 (Real.logb 2 n) / Real.sqrt (Real.logb 2 n)
    else 0
  let b : ℝ := (k : ℝ) * m / Real.sqrt (Real.logb 2 m)
  if m ≤ 1 then a else min a b

/-- ETH as stated in the introduction: there is a constant `δ > 0` such that 3-SAT cannot be solved
in `O(2^{δn})` time. "Solved" = a deterministic machine which, on every 3-CNF `I` on `I.n`
variables (any number of clauses), halts with the correct one-bit decision; the `O` is a constant
`C > 0` with the bound `⌈C·2^{δn}⌉₊` steps for every such input. -/
def ETH : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ¬ ∃ (tm : FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool),
      (∀ k, Finite (tm.Γ k)) ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ I : Inst, IsKCNF 3 I →
          HaltsWithOutput tm eIn eOut (encInst I) (encDec I) ⌈C * (2 : ℝ) ^ (δ * (I.n : ℝ))⌉₊

/-- The negation of ETH. -/
theorem reading_eth_false : ¬ ETH := sorry

/-- Theorem 2: for every `δ > 0` a deterministic machine outputs the number of satisfying
assignments of every 3-CNF on `I.n` variables (any number of clauses) within `⌈C·2^{δn}⌉₊` steps,
with `C > 0` depending on `δ`. -/
theorem reading_thm_2 : ∀ δ : ℝ, 0 < δ →
    ∃ (tm : FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool),
      (∀ k, Finite (tm.Γ k)) ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ I : Inst, IsKCNF 3 I →
          HaltsWithOutput tm eIn eOut (encInst I) (encOut I (countSat I))
            ⌈C * (2 : ℝ) ^ (δ * (I.n : ℝ))⌉₊ := sorry

/-- Theorem 1: one deterministic machine, for every `k`, counts the satisfying assignments of every
k-CNF `I` in which all `I.n` variables occur, with `m = I.clauses.length` clauses, within
`⌈C·2^{c·expo k n m}⌉₊` steps, where `C` and `c` are absolute constants (the `O(·)` of display (1)). -/
theorem reading_thm_1 :
    ∃ (tm : FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool),
      (∀ k, Finite (tm.Γ k)) ∧
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∀ (k : ℕ) (I : Inst), IsKCNF k I → AllOccur I →
          HaltsWithOutput tm eIn eOut (encInst I) (encOut I (countSat I))
            ⌈C * (2 : ℝ) ^ (c * expo k I.n I.clauses.length)⌉₊ := sorry

/-!
## Comment block: ambiguities and choices

MODEL. Mathlib's `FinTM2` (`Mathlib/Computability/TuringMachine/Computable.lean`): finitely many
stacks, states, labels; each step does one stack operation (O(1) work, one symbol read/written per
stack); `TM2OutputsInTime` counts steps. The input is written on stack `k₀`, the output read from
`k₁` at halt. No step does unbounded arithmetic, reads the whole input at once, or runs a loop. Two
gaps in `FinTM2` are filled by hand: (i) it only requires `Fintype (Γ k₀)`, so the other stacks
could have infinite alphabets; I require `∀ k, Finite (tm.Γ k)`. (ii) `tm` is an existential, so its
bundled instances (`Fintype K`, `DecidableEq K`, ...) become local instances; they are the ones used by
`initList`/`haltList`, so nothing else changes. The paper uses the word RAM. A word RAM with
unit-cost word operations is simulated by a multi-stack TM with polynomial overhead in time. This
changes the exponent only by a constant factor. Hence Theorem 1 carries `2^{c·expo}` with an absolute
`c` (the paper's O in the exponent), and Theorem 2/ETH absorb it into `δ`. A TM run of T steps is a
RAM run of O(T) steps, so a TM claim implies the RAM claim; the converse costs a polynomial, which is
absorbed by the exponent constant c (Theorem 1) or by δ (Theorem 2, ETH).

TIME. Time is a function of the input, but the input length is not the right parameter (it depends on
m as well), so I bound steps for each instance by `⌈C·2^{...}⌉₊` with the parameters the claim names
(`n`, and `n, k, m` for Theorem 1). The O-constant `C` is global over all instances: for Theorem 2 it
depends on δ and not on k, since the instances are 3-CNFs. "For all n" vs "for large n": for a fixed
`n` there are finitely many valid instances (clauses are sets of at most `2n` literals, and the
formula is a list of distinct clause-sets), so small `n` only affect `C`. Hence the "for all n" form is
equivalent to the "for large n" form up to the constant; I use "for all".

ENCODING. Input is a string over Bool: unary `n`, then for each clause its literals as
`1, sign, index` (index in `Nat.size n` bits), then `0` ending the clause. Parsing is unambiguous. The
input is a list, so the machine must handle every ordering of clauses and literals; duplicates
are excluded by the set condition in `IsKCNF`. A `Finset.toList` or `Encodable` encoding would be a
choice with no canonical meaning (and Encodable can blow up the length), so I avoided both. Length is
`O(n + Σ|C|·(n_bits+2))`. For Theorem 1 the unary header is at most `k·m + 1` bits since `n ≤ k·m`
when every variable occurs. Output of counting: the count in `n+1` bits, least significant first.
Output of ETH: one bit `[0 < count]`.

DEFINITIONS. Literal: `Lit n` with `var : Fin n`, sign `pos : Bool`. Clause: a `List (Lit n)` with no
repeated literal (Nodup), at most k entries. Formula: list of clauses, distinct as sets. "A formula on
n variables": all variables are in `Fin n` (Theorem 2, not required to occur). "Variables occur":
`AllOccur` (Theorem 1). Satisfying assignment: `σ : Fin n → Bool` with each clause containing a
literal with `σ var = pos`. The count is `Nat.card` of the subtype: no decidability needed, and it is
the true count (0 if the set is empty, finite in all cases).

ORDER OF QUANTIFIERS. Theorem 1: ∃ machine, then ∃ C, c, then ∀ k, ∀ I. One machine for all k, the
constants absolute. Theorem 2: ∀ δ > 0, ∃ machine, ∃ C (depends on δ). ETH: ∃ δ, and the machine is
universal (negation of ∃ machine).

JUNK VALUES.
- `Real.logb 2 0 = 0` and `Real.logb 2 1 = 0` (`log 0 = 0` in Lean), `√0 = 0`, `x/0 = 0`.
  In `expo`: for `n ≤ 1` (`loglog n` undefined, and `log n = 0` gives division by 0), I set the first
  term to 0. This is harmless: `n ≤ 1` gives at most 4 distinct clauses with at most 2 literals, so
  the input is bounded and `C` absorbs it. For `n = 2`, `log log 2 = 0` gives 0 naturally, which is
  also harmless (at most 16 clauses, bounded input).
  For `m ≤ 1` (`log m = 0`, so the second term divides by 0) the true value is +∞. Writing 0 instead
  would make the bound `C·2^0` for instances with one clause and arbitrarily many variables `n ≤ k`
  (input length ~ n log n, unbounded), which no machine meets, so the claim would be false as written.
  So for `m ≤ 1` I drop the second term. The first term then gives the paper's bound for those
  instances. That is the choice that avoids making the claim harder than the paper's.
  For `m ≥ 2`, `log m ≥ 1`, so `√log m ≥ 1`: no junk. `log log n ≥ 0` for `n ≥ 2`: no junk.
- ℕ subtraction: none in the definitions (`bitsFixed`, `unary`, `Nat.size` are subtraction-free).
  `Nat.size n ≥ bits of any index < n`, so every literal index fits.
- `⌈·⌉₊` of a negative: the argument `C·2^{...}` is positive for `C > 0`, so `⌈·⌉₊` is the honest
  ceiling; no truncation to 0 occurs.
- `2^{x}` is `Real.rpow` with base 2 > 0: no junk.
- `k·m/√log m` with `k = 0`: 0; `k = 0` forces `n = 0` (no literals) so the instance is bounded.

WHAT THE CHOICES CHANGE. (1) The input is a list in which every ordering is allowed; the machine must
work for all of them, which is the paper's "set" semantics made literal. (2) Duplicates are excluded
by the promise (the paper's "no clause repeated"); an algorithm is not required to handle them. This
makes the claims EASIER than a version requiring behaviour on inputs with duplicates, and is what the
paper says. (3) Time is steps of a multi-stack TM, not word-RAM steps: a polynomial overhead, which
only shifts the exponent by a constant (see MODEL); I keep the exponent constant `c` in Theorem 1.
(4) The ETH claim quantifies over 3-CNFs with any number of clauses and any `n`, matching "3-SAT".
-/

end ReaderETHC
