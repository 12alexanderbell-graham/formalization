import Mathlib

namespace ReaderETHB

open Turing

/-! ## Formulas -/

/-- A literal on `n` variables `x_0 … x_{n-1}`: a variable and a sign (`true` = positive). -/
abbrev Lit (n : ℕ) := Fin n × Bool

/-- A clause: a set of literals (so a clause is a set; it may be empty or contain `x` and `¬x`). -/
abbrev Clause (n : ℕ) := Finset (Lit n)

/-- A CNF formula on `n` variables: a SET of clauses (no clause repeated). -/
abbrev CNF (n : ℕ) := Finset (Clause n)

/-- `F` is a `k`-CNF: every clause has at most `k` literals. -/
def IsKCNF {n : ℕ} (k : ℕ) (F : CNF n) : Prop := ∀ C ∈ F, C.card ≤ k

/-- Variable `i` occurs in some clause of `F`. -/
def Occurs {n : ℕ} (F : CNF n) (i : Fin n) : Prop := ∃ C ∈ F, ∃ l ∈ C, l.1 = i

/-- A literal `(v, s)` is true under `a` iff `a v = s`. -/
def LitTrue {n : ℕ} (a : Fin n → Bool) (l : Lit n) : Prop := a l.1 = l.2

/-- `a` satisfies `F`: every clause contains a true literal (the empty clause is never satisfied,
the empty formula always). -/
def Sat {n : ℕ} (a : Fin n → Bool) (F : CNF n) : Prop := ∀ C ∈ F, ∃ l ∈ C, LitTrue a l

/-- The number of satisfying assignments of the `n` variables `x_0 … x_{n-1}` (all `2^n`
assignments are counted, whether or not a variable occurs). -/
noncomputable def count {n : ℕ} (F : CNF n) : ℕ := Nat.card {a : Fin n → Bool // Sat a F}

/-- The 3-SAT answer as a number: `1` if satisfiable, `0` otherwise. -/
noncomputable def satBit {n : ℕ} (F : CNF n) : ℕ := if 0 < count F then 1 else 0

/-! ## Input encoding -/

/-- The input alphabet (finite). -/
inductive Sym
  | zero | one | sep | stop
  deriving DecidableEq

instance : Fintype Sym := ⟨{Sym.zero, Sym.one, Sym.sep, Sym.stop}, by intro x; cases x <;> simp⟩

/-- A natural number in binary, least significant bit first (`0` is the empty word). -/
def encNat (i : ℕ) : List Sym := (Nat.bits i).map (fun b => if b then Sym.one else Sym.zero)

/-- A literal: variable index in binary, a separator, one sign symbol. -/
def encLit {n : ℕ} (l : Lit n) : List Sym :=
  encNat l.1.val ++ [Sym.sep, if l.2 then Sym.one else Sym.zero]

/-- `w` is an encoding of `F` as an input on `n` variables: the header `n` in binary and a `stop`,
then the clauses in an arbitrary order (each clause as its literals in an arbitrary order, no
literal listed twice, followed by `stop`). The machine must work for EVERY such listing. -/
def Encodes {n : ℕ} (F : CNF n) (w : List Sym) : Prop :=
  ∃ cs : List (List (Lit n)),
    (cs.map List.toFinset).Nodup ∧ (∀ c ∈ cs, c.Nodup) ∧
    F = (cs.map List.toFinset).toFinset ∧
    w = encNat n ++ [Sym.stop] ++ (cs.map (fun c => c.flatMap encLit ++ [Sym.stop])).flatten

/-! ## Machine model: Mathlib's `FinTM2` (multi-stack Turing machine) -/

/-- An algorithm: a `Turing.FinTM2` (finite set of stacks, finite stack alphabets, finitely many
labels and finitely many states, one constant-size statement per step), whose input stack has
alphabet `Sym` and whose output stack has alphabet `Bool`. Mathlib only asks the input stack
alphabet to be finite; we additionally require every stack alphabet to be finite. -/
structure Algo where
  tm : FinTM2
  inAlpha : tm.Γ tm.k₀ ≃ Sym
  outAlpha : tm.Γ tm.k₁ ≃ Bool
  allFinite : ∀ k, Nonempty (Fintype (tm.Γ k))

/-- Started on the input word `w` (the input stack holds `w`, first symbol on top, all other
stacks empty), the algorithm halts after at most `T` steps with exactly `out` on the output stack
(first element on top), all other stacks empty and the state reset to the initial state
(Mathlib's `haltList`). -/
def Runs (A : Algo) (w : List Sym) (out : List Bool) (T : ℕ) : Prop :=
  Nonempty (TM2OutputsInTime A.tm (w.map A.inAlpha.symm) (some (out.map A.outAlpha.symm)) T)

/-! ## ETH and the theorems -/

/-- "3-SAT can be solved in `O(2^{δ n})` time": one algorithm that on every 3-CNF `F` on `n`
variables (any number of clauses), given as any encoding, halts with the bit of `satBit F`
(`[true]` or `[]`), in at most `C * 2^{δ n}` steps for a constant `C` independent of the formula. -/
def Solves3SATIn (δ : ℝ) : Prop :=
  ∃ A : Algo, ∃ C : ℝ, ∀ (n : ℕ) (F : CNF n) (w : List Sym), IsKCNF 3 F → Encodes F w →
    ∃ T : ℕ, Runs A w (Nat.bits (satBit F)) T ∧ (T : ℝ) ≤ C * (2 : ℝ) ^ (δ * n)

/-- ETH: there is `δ > 0` such that 3-SAT cannot be solved in `O(2^{δ n})` time. -/
def ETH : Prop := ∃ δ : ℝ, 0 < δ ∧ ¬ Solves3SATIn δ

theorem reading_eth_false : ¬ ETH := sorry

/-- Theorem 2. -/
theorem reading_thm_2 :
    ∀ δ : ℝ, 0 < δ → ∃ A : Algo, ∃ C : ℝ, ∀ (n : ℕ) (F : CNF n) (w : List Sym),
      IsKCNF 3 F → Encodes F w →
      ∃ T : ℕ, Runs A w (Nat.bits (count F)) T ∧ (T : ℝ) ≤ C * (2 : ℝ) ^ (δ * n) := sorry

/-- The two terms of display (1), for real `k, n, m`. -/
noncomputable def term1 (k n : ℝ) : ℝ :=
  k ^ 2 * n * Real.logb 2 (Real.logb 2 n) / Real.sqrt (Real.logb 2 n)

noncomputable def term2 (k m : ℝ) : ℝ := k * m / Real.sqrt (Real.logb 2 m)

/-- Theorem 1. One algorithm for all `k`; absolute constants `c`, `N` (independent of `k`);
for inputs with `N ≤ n` and `N ≤ m` the time is at most `2 ^ (c * min term1 term2)`. -/
theorem reading_thm_1 :
    ∃ A : Algo, ∃ c : ℝ, ∃ N : ℕ, ∀ (k n : ℕ) (F : CNF n) (w : List Sym),
      IsKCNF k F → (∀ i, Occurs F i) → Encodes F w →
      ∃ T : ℕ, Runs A w (Nat.bits (count F)) T ∧
        (N ≤ n → N ≤ F.card →
          (T : ℝ) ≤ (2 : ℝ) ^ (c * min (term1 k n) (term2 k F.card))) := sorry

/-!
## Ambiguities and choices

* Machine model. No word RAM in Mathlib. I use `Turing.FinTM2` / `TM2OutputsInTime` (stack
  machine: finitely many stacks, finite labels and states; one step = one finite loop-free
  statement of pushes/pops/peeks/loads/branches ending in a `goto`/`halt`). I added `allFinite`
  (all stack alphabets finite; Mathlib only requires the input one) so no step can touch an
  unbounded symbol. Transition functions are arbitrary functions on finite sets (finite tables).
  No unbounded arithmetic, no random access, no unbounded loop in a step. Cost versus the word
  RAM: this model is polynomially slower (no random access/word operations), so the exponent
  claims here are for a weaker machine; the O() in the exponent of (1) absorbs a polynomial
  overhead in the input length only where the exponent is at least logarithmic in it, so Thm 1
  here is not formally identical to the word-RAM statement (a modelling gap, not made easier:
  a TM2 can be simulated by a word RAM in linear time, so TM2-time upper bounds imply word-RAM ones).
* Input. A pair (n, F) as a word over a 4-symbol alphabet (`Sym`): n in binary, then clauses
  in an arbitrary order, literals in arbitrary order. The algorithm must handle every listing.
  Input length is O(m·k·log n); no claim is made about it (time is in n, or in n, m, k).
  k is not given to the machine (it can read it off; bounds for bigger k are weaker).
* Variables are `Fin n` (0-indexed, x_1..x_n of the paper). "On n variables": F : CNF n, any
  variables may be absent; "n variables occur": additionally `∀ i, Occurs F i` (Theorem 1).
  The count ranges over all assignments of `Fin n`. A k-CNF: clauses are sets of at most k
  literals (tautological and empty clauses allowed); `F` a `Finset` so no repeated clause.
* Output. Count: `Nat.bits` of the count (least significant bit first, on top of the output
  stack, canonical: `0` is the empty list). Decision (ETH): `Nat.bits (satBit F)`, i.e. `[true]`/`[]`.
  Mathlib's `haltList` additionally demands empty other stacks and the initial state at halt;
  that costs a machine at most a linear clean-up.
* Time = number of `step`s, `TM2OutputsInTime` (halts within T steps). T is existential and
  bounded by a real number, so no `⌊·⌋` or ℕ-subtraction is needed.
* O(2^{δn}): ∃ C ∀ n (C absorbs small n: finitely many formulas for each n). C and the
  algorithm depend on δ (as the paper says). Real power `2^(δ*n)` with `Real.rpow`, base > 0.
* Display (1): `2^{O(min{...})}` read as ∃ absolute c and N such that for n ≥ N, m ≥ N the
  time is ≤ 2^(c·min). Junk: for n ≥ N ≥ 3 and m ≥ N ≥ 3 all logs are > 0 and sqrt arguments are
  > 0, no junk arises. For tiny n, m the real-Lean terms are 0 (log 0 = log 1 = 0, x/0 = 0),
  which would make the bound `2^0 = 1`, i.e. harder, not easier; and the hypotheses N ≤ n,
  N ≤ m remove those cases anyway. Correctness (halting with the right count) is demanded for all inputs.
  c, N are before the choice of k (uniform in k), which is the stronger reading of "absolute".
  If N were allowed to depend on k, the claim would be weaker. m = F.card is the number of clauses.
  The paper's m ≥ 2 vs m = 1 case (division by log 1 = 0, true value ∞) is excluded by N ≥ 3.
  Requiring both N ≤ n and N ≤ m (rather than min over the valid terms) is the literal
  asymptotic reading; it leaves unconstrained instances with n < N or m < N.
* `Nat.card` of a subtype of the finite type `Fin n → Bool` is the true cardinality.
-/

end ReaderETHB
