import Mathlib

/-!
# Blind reading A: "A 2^{o(n)} time algorithm for 3-SAT" (ETH refutation)

Claims stated (all `sorry`):
* `reading_eth_false` : ¬ ETH   (ETH as in the introduction: ∃ δ > 0, 3-SAT is not solvable in O(2^{δn}) time)
* `reading_thm_2`     : Theorem 2 (∀ δ > 0, a deterministic algorithm counts #3-SAT on n variables in O(2^{δn}))
* `reading_thm_1`     : Theorem 1 (one deterministic algorithm, all k, time 2^{O(min{k²n loglog n/√log n, km/√log m})})

Machine model: Mathlib's bundled multi-stack Turing machine `Turing.FinTM2` (finitely many stacks,
labels, internal states), with time = number of applications of `FinTM2.step`, measured by Mathlib's
`Turing.TM2OutputsInTime` (input on stack `k₀`, the machine must halt with exactly the output on
stack `k₁`, all other stacks empty, the internal state reset).  See the comment block at the end.
-/

namespace ReaderETHA

open Turing

/-! ## Formulas -/

/-- A literal over the variables `x_1, …, x_n` (here indexed by `Fin n`): the variable and its sign
(`true` = positive literal `x_i`, `false` = negative literal `¬x_i`). -/
abbrev Literal (n : ℕ) : Type := Fin n × Bool

/-- A clause is a SET of literals (a disjunction). -/
abbrev Clause (n : ℕ) : Type := Finset (Literal n)

/-- A CNF formula on `n` variables is a SET of clauses (no clause repeated), as in Section 2. -/
abbrev CNF (n : ℕ) : Type := Finset (Clause n)

/-- `F` is a k-CNF: every clause contains at most `k` literals. -/
def IsKCNF (k : ℕ) {n : ℕ} (F : CNF n) : Prop :=
  ∀ C ∈ F, C.card ≤ k

/-- "A formula in which n variables occur": a formula on `n` variables each of which occurs
(positively or negatively) in some clause. -/
def AllVarsOccur {n : ℕ} (F : CNF n) : Prop :=
  ∀ i : Fin n, ∃ C ∈ F, ∃ b : Bool, (i, b) ∈ C

/-- An assignment `a : Fin n → Bool` satisfies a literal `(i, b)` iff `a i = b`;
it satisfies a clause iff it satisfies one of its literals; it satisfies `F` iff it satisfies
every clause. -/
def Satisfies {n : ℕ} (a : Fin n → Bool) (F : CNF n) : Prop :=
  ∀ C ∈ F, ∃ l ∈ C, a l.1 = l.2

/-- The number of satisfying assignments of the `n` variables `x_1, …, x_n`
(all `2^n` assignments are considered, including of variables that occur in no clause). -/
noncomputable def numSat {n : ℕ} (F : CNF n) : ℕ :=
  Nat.card {a : Fin n → Bool // Satisfies a F}

/-! ## Input encoding -/

/-- The finite input alphabet. -/
inductive Sym : Type
  | b0 | b1 | posLit | negLit | endLit | endClause
  deriving DecidableEq

/-- A natural number in binary, least significant bit first (`0` ↦ empty word; it is always
delimited by other symbols, so this is unambiguous). -/
def encNat (x : ℕ) : List Sym :=
  (Nat.bits x).map fun b => if b then Sym.b1 else Sym.b0

/-- A literal: its sign symbol, the (0-based) index of its variable in binary, an end marker. -/
def encLit {n : ℕ} (l : Literal n) : List Sym :=
  (if l.2 then Sym.posLit else Sym.negLit) :: (encNat l.1.val ++ [Sym.endLit])

/-- A clause, presented as a list of its literals, followed by an end marker. -/
def encClause {n : ℕ} (c : List (Literal n)) : List Sym :=
  c.flatMap encLit ++ [Sym.endClause]

/-- The input word: the number `n` of variables in binary, an end marker, then the clauses.
Its length is `O(log n + Σ_C (|C| + 1)(log n + 2)) = O(m k log n)` for a k-CNF with m clauses. -/
def encode (n : ℕ) (L : List (List (Literal n))) : List Sym :=
  encNat n ++ [Sym.endLit] ++ L.flatMap encClause

/-- `L` is a presentation of the set-formula `F`: a list of clauses, each a list of literals,
without repeated literals in a clause, without repeated clauses, whose set of clauses is `F`.
The algorithm must work for every presentation (any order of clauses and of literals). -/
def Presents {n : ℕ} (F : CNF n) (L : List (List (Literal n))) : Prop :=
  (∀ c ∈ L, c.Nodup) ∧ (L.map List.toFinset).Nodup ∧ ∀ C : Clause n, C ∈ F ↔ C ∈ L.map List.toFinset

/-! ## Machines and time -/

/-- `tm` is an admissible machine with input alphabet `Sym` and output alphabet `Bool`:
the equivalences identify its input/output stack alphabets, and every stack alphabet is finite
(Mathlib's `FinTM2` only asks it of the input stack; the other ones are effectively finite anyway,
we exclude even the appearance of an infinite alphabet). -/
def Admissible (tm : FinTM2) : Prop :=
  ∀ k : tm.K, Finite (tm.Γ k)

/-- On input `w`, the machine `tm` halts with output `out` on its output stack after at most `B`
steps (`B` real; a negative `B` cannot be met since step counts are natural numbers, which only
makes a claim harder). -/
def OutputsWithin (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Sym) (outA : tm.Γ tm.k₁ ≃ Bool)
    (w : List Sym) (out : List Bool) (B : ℝ) : Prop :=
  ∃ t : ℕ, (t : ℝ) ≤ B ∧
    Nonempty (TM2OutputsInTime tm (w.map inA.symm) (some (out.map outA.symm)) t)

/-! ## ETH -/

/-- "3-SAT can be solved in O(2^{δn}) time": one deterministic machine and one constant `c` such
that for every 3-CNF `F` on `n` variables and every presentation of it, the machine outputs the
one-bit list `[true]` if `F` is satisfiable and `[false]` otherwise, within `c · 2^{δn}` steps. -/
def SolvesThreeSATInTime (δ : ℝ) : Prop :=
  ∃ (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Sym) (outA : tm.Γ tm.k₁ ≃ Bool) (c : ℝ),
    Admissible tm ∧
    ∀ (n : ℕ) (F : CNF n), IsKCNF 3 F → ∀ L, Presents F L →
      OutputsWithin tm inA outA (encode n L) [decide (0 < numSat F)] (c * (2 : ℝ) ^ (δ * n))

/-- The Exponential Time Hypothesis as the introduction states it: there is a constant `δ > 0` such
that 3-SAT cannot be solved in `O(2^{δn})` time. -/
def ETH : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ¬ SolvesThreeSATInTime δ

/-- The paper's headline: ETH is false. -/
theorem reading_eth_false : ¬ ETH := sorry

/-! ## Theorem 2 -/

/-- Theorem 2: for every `δ > 0` there is a deterministic algorithm that computes the number of
satisfying assignments of a 3-CNF on `n` variables, with any number of clauses, in time
`O(2^{δn})`.  The output is the count in binary (`Nat.bits`, least significant bit on top of the
output stack); the machine and the constant `c` may depend on `δ`. -/
theorem reading_thm_2 :
    ∀ δ : ℝ, 0 < δ →
      ∃ (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Sym) (outA : tm.Γ tm.k₁ ≃ Bool) (c : ℝ),
        Admissible tm ∧
        ∀ (n : ℕ) (F : CNF n), IsKCNF 3 F → ∀ L, Presents F L →
          OutputsWithin tm inA outA (encode n L) (Nat.bits (numSat F))
            (c * (2 : ℝ) ^ (δ * n)) := sorry

/-! ## Theorem 1 -/

/-- `log₂` with the denominator junk removed: `max 1 (log₂ x)`.  For `x ≥ 2` this is `log₂ x`;
it is used only under the square roots in the denominators of (1), where the paper's expression is
undefined (`√(log 1) = 0`) for `x ∈ {0, 1}`. -/
noncomputable def lgDen (x : ℕ) : ℝ :=
  max 1 (Real.logb 2 x)

/-- The exponent of display (1): `min { k² n log log n / √(log n), k m / √(log m) }`, `log = log₂`.
`log log n` is `Real.logb 2 (Real.logb 2 n)`: for natural `n ≥ 2` it is the true value (≥ 0);
for `n ∈ {0, 1}` it is the junk value `0` (the paper's value is undefined there); both terms of
the `min` are `≥ 0`. -/
noncomputable def exponentOne (k n m : ℕ) : ℝ :=
  min ((k : ℝ) ^ 2 * n * Real.logb 2 (Real.logb 2 n) / Real.sqrt (lgDen n))
      ((k : ℝ) * m / Real.sqrt (lgDen m))

/-- Theorem 1 (Main Theorem): there is ONE deterministic algorithm and ONE absolute constant `C`
such that for every `k`, every k-CNF `F` with `m = |F|` clauses in which `n` variables occur
(the variables are `x_1, …, x_n`, each occurring), and every presentation of `F`, the algorithm
outputs the number of satisfying assignments of these `n` variables (in binary) within
`2^{C · (E + 1)}` steps, `E` the exponent of (1).  (The `+ 1` only matters where `E < 1`, i.e. on
degenerate inputs of bounded size: see the comment block.) -/
theorem reading_thm_1 :
    ∃ (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Sym) (outA : tm.Γ tm.k₁ ≃ Bool) (C : ℝ),
      Admissible tm ∧
      ∀ (k n : ℕ) (F : CNF n), IsKCNF k F → AllVarsOccur F → ∀ L, Presents F L →
        OutputsWithin tm inA outA (encode n L) (Nat.bits (numSat F))
          ((2 : ℝ) ^ (C * (exponentOne k n F.card + 1))) := sorry

/-!
## Ambiguities and choices

**Literal, clause, CNF.**  A literal is `(i, b) : Fin n × Bool` (variable `x_{i+1}`, sign `b`).
A clause is a `Finset` of literals (so no repeated literal; a clause may contain both `x` and `¬x`,
it is then always satisfied; the empty clause is allowed and is never satisfied).  A CNF is a
`Finset` of clauses, exactly as Section 2 says ("a set of clauses, i.e. no clause is repeated").
k-CNF: every clause has at most `k` literals ("clauses containing at most k literals"); "3-SAT"
accordingly means clauses of at most 3 literals.  With finset clauses there are at most `2^{2n}`
clauses on `n` variables (the paper's bound `(2n+1)^k` also holds for k-CNFs).

**On n variables vs in which n variables occur.**  "On n variables": `F : CNF n`, the variables are
`x_1..x_n` = `Fin n`, not all need occur; the count ranges over all `2^n` assignments of them, so
`n` must be part of the input (it is: `encode` starts with `n` in binary).  "In which n variables
occur" (Theorem 1): additionally `AllVarsOccur F`, following the paper's Notation literally (the
occurring variables ARE `x_1..x_n`; a formula with other variable names is a renaming of one of
these, which an algorithm can normalise in time polynomial in the input).

**Satisfying assignment and count.**  `Satisfies a F`; `numSat F = Nat.card {a // Satisfies a F}`
(finite, `≤ 2^n`).  For ETH the output is the one-bit list `[decide (0 < numSat F)]`; for Theorems
1 and 2 it is `Nat.bits (numSat F)` (binary, least significant bit first, `0 ↦ []`), over output
alphabet `Bool`.  A binary count of up to `n + 1` bits costs at most `O(n)` steps to write: harmless.

**Input encoding.**  Over the 6-letter alphabet `Sym`: `n` in binary, a marker, then each clause as
its literals (sign symbol, variable index in binary, marker) followed by a clause marker.  Length
`Θ(log n + Σ_C (|C|+1)(log n + 1))`, so `O(n³ log n)` for 3-CNFs (polynomial in n as the brief says)
and `O(m k log n + log n)` in general.  Since a `Finset` has no canonical order, the machine must
answer correctly for EVERY presentation `L` (`Presents F L`: no repeated literals, no repeated
clauses, set of clauses = F).  This is at least as demanding as a canonical sorted encoding.
Repeated clauses are excluded in the presentation, otherwise the input length (hence reading time)
would be unbounded for fixed `n`, `m`.

**Machine model.**  Mathlib's `Turing.FinTM2`: finitely many stacks `K`, finite label set `Λ`,
finite internal state set `σ`, and here every stack alphabet finite (`Admissible`).  One step
executes one label's statement, a finite tree of push/peek/pop/load/branch ending in a goto/halt:
a bounded number of elementary stack operations, no loop inside a step, no unbounded arithmetic
(the `load`/`branch` functions act on the FINITE state set), no whole-input reading.  Time =
number of steps (`TM2OutputsInTime`, i.e. `StateTransition.EvalsToInTime`), required to reach the
halting configuration `haltList` (output on stack `k₁`, other stacks empty, state reset; cleaning
up at most doubles the time).  Deterministic: `step` is a function.
What this changes versus the paper's word RAM: a multi-stack machine (≥ 2 stacks = one tape)
and a multitape TM simulate each other with constant-factor overhead; a word RAM with word size
`Θ(log(input length))` simulates a TM with constant overhead, and a TM simulates such a word RAM
with polynomial overhead `T ↦ T^{O(1)}`.  Hence:
 * Theorem 2 / ¬ETH: "∀ δ > 0, time O(2^{δn})" is invariant under polynomial overhead
   (`(c 2^{δn})^a = c^a 2^{aδn}`, and δ is arbitrary), also input length `poly(n)` ≤ `2^{δn}` for
   large n.  So the TM statements are equivalent to the RAM ones.
 * Theorem 1: `(2^{C(E+1)})^a = 2^{aC(E+1)}`: still an absolute constant; the input length
   `O(mk log n + log n)` is `2^{O(E+1)}` (for k, m ≥ 2, `km/√log m ≥ log(mk) ≥ ...` up to constants,
   and `n ≤ km`), so the TM statement is equivalent to the RAM one up to the absolute constant.
 Mathlib's model is no stronger than the RAM (it is weaker per step), so nothing is made easier.
 We do NOT use `TM2ComputableInTime`, whose time bound is a function of the input LENGTH only; the
 claims bound time in terms of `n` (and `k`, `m`), so the bound is stated per input.

**"O(2^{δn})".**  `∃ c, ∀ n, ∀ F, ∀ L, steps ≤ c · 2^{δ n}` (for all n, not only large n).  The
two readings are equivalent: for each fixed `n` there are only finitely many 3-CNFs on n variables
(finset clauses) and finitely many presentations, so finitely many small-n inputs can be absorbed
into `c`.  The constant `c` and the machine depend on δ (Theorem 2: "The algorithm depends on δ").
In ETH the constant is under the "cannot": ETH = ∃ δ > 0, ¬ ∃ machine ∃ c, ….  δ is real.

**Theorem 1 quantifiers.**  `∃ tm, ∃ C, ∀ k, ∀ n, ∀ F` ("There is a deterministic algorithm" —
one machine for all k; "the O(·) hides an absolute constant" — C independent of k, n, m).  `k` is
not part of the input; since the bound is monotone in `k`, quantifying over every `k` with
`IsKCNF k F` is the same as using the maximal clause width.  `m = F.card` (distinct clauses).
"2^{O(E)}" is read as `2^{C (E + 1)}`.  The `+1`: the paper's exponent can be `0` or undefined on
degenerate inputs (`n ≤ 2` gives `log log n = 0`; `k = 0` or `m = 0` gives `0`), and a literal
`2^{C·0} = 1` step would make the claim false for reasons that have nothing to do with the paper
(the machine must read its input).  `2^{C(E+1)} = 2^C · 2^{CE}` is a constant factor; it is only
not absorbed when `E < 1`, which (with `lgDen`) needs `k = 0`, `m = 0` or `n ≤ 2`, and then the
formula has bounded size (`n ≤ 2` ⇒ at most 16 finset clauses of at most 4 literals; `k = 0` or
`m = 0` with all variables occurring ⇒ `n = 0`), so the `+1` only grants constant time on
finitely many input shapes: it cannot make the claim easier in any substantive way.

**Junk values.**
 * `log₂` is `Real.logb 2`, of a natural cast, never of a negative number.
 * `log₂ 0 = log₂ 1 = 0` (Mathlib junk/true): in the denominators `√(log n)`, `√(log m)` this would
   give division by `0` (Lean: `x / 0 = 0`), i.e. a 0 exponent and the false demand of `O(1)` steps,
   e.g. at `m = 1` (one clause, up to k variables: the output alone has up to k bits).  The paper's
   expression is undefined there.  We use `lgDen x = max 1 (log₂ x)`, equal to `log₂ x` for
   `x ≥ 2` (no change where the paper's formula is defined) and `1` for `x ∈ {0,1}`; so no division
   by zero and `√` only of numbers `≥ 1`.  At `m = 1` this gives `k·1/1 = k`, a bound still forcing
   `2^{O(k)}` time, while the true problem needs `Ω(k)`.
 * `log₂ log₂ n`: for natural `n ≥ 2`, `log₂ n ≥ 1` so `log₂ log₂ n ≥ 0` is the true value; for
   `n ∈ {0, 1}` it is the junk `log₂ 0 = 0`, multiplied by `n ∈ {0,1}`: the n-term is `0`, the
   minimum is then `0`, covered by the `+1` discussion (bounded inputs).  No negative exponent
   arises: both terms of the `min` are `≥ 0`.
 * No ℕ subtraction, no `⌊·⌋₊`: the step count `t : ℕ` is compared to a real bound `B`
   (`(t : ℝ) ≤ B`), so a negative or tiny constant only makes a claim harder.
 * `c * 2^{δ n}` with `c ≤ 0` is unsatisfiable, i.e. harder, never easier.

**Other choices.**  Deterministic algorithm = deterministic machine (Mathlib's `step` is a
function).  ETH's "3-SAT" is the decision problem over the same encoding; refuting the
deterministic-time ETH (as stated: "cannot be solved in O(2^{δn}) time") is what Theorem 2 gives.
The machine only has to behave correctly on valid encodings (no requirement on garbage input).
-/

end ReaderETHA
