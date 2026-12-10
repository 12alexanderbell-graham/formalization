import Mathlib

/-!
Blind reading C (Haiku) of arXiv:2610.06783v1, Alman and Vassilevska Williams.
Machine model: a word RAM whose words have w(n) = c * ⌈log₂(n+2)⌉ bits, with a
finite program (a list of instructions), one step per executed instruction.
The claims are stated with `sorry`; the definitions are the reader's own.
See the comment block at the end of this file for every choice.
-/

namespace Reader3SC

open Filter

/-! ### Words and integers -/

/-- Reduction mod 2^w: the unique word in `{0, …, 2^w - 1}` congruent to `x`. -/
def wrap (w : ℕ) (x : ℤ) : ℕ := (x % (2 : ℤ) ^ w).toNat

/-- Signed reading of a word of `w` bits (two's complement style):
words below 2^(w-1) are themselves, the others are shifted down by 2^w. -/
def decodeInt (w x : ℕ) : ℤ :=
  if x < 2 ^ (w - 1) then (x : ℤ) else (x : ℤ) - (2 : ℤ) ^ w

/-! ### Word RAM -/

/-- Instructions of a word RAM with `R` registers. Each executed instruction is one step.
`Fin R` are register names; memory addresses and input cell numbers are words. -/
inductive Instr (R : ℕ) where
  | const (r : Fin R) (v : ℕ)         -- r := v (v is a constant of the program, reduced mod 2^w)
  | size (r : Fin R)                  -- r := n (the size parameter, see `Runs`)
  | input (r s : Fin R)               -- r := input cell number s (0 if the cell is empty)
  | add (r s t : Fin R)               -- r := s + t mod 2^w
  | sub (r s t : Fin R)               -- r := s - t mod 2^w
  | mul (r s t : Fin R)               -- r := s * t mod 2^w
  | div (r s t : Fin R)               -- r := ⌊s / t⌋ (0 if t = 0)
  | rem (r s t : Fin R)               -- r := s mod t (s if t = 0)
  | band (r s t : Fin R)              -- bitwise and
  | bor (r s t : Fin R)               -- bitwise or
  | bxor (r s t : Fin R)              -- bitwise xor
  | lt (r s t : Fin R)                -- r := 1 if s < t, else 0
  | load (r s : Fin R)                -- r := mem[s]
  | store (s t : Fin R)               -- mem[s] := t
  | emit (r : Fin R)                  -- append the word r to the output tape
  | jmpz (r : Fin R) (target : ℕ)     -- if r = 0 then go to instruction target, else go to next
  | jmp (target : ℕ)                  -- go to instruction target
  | halt                              -- stop

/-- A configuration: program counter, registers, memory (words; unwritten cells are 0),
and the output tape written so far. -/
structure Config (R : ℕ) where
  pc : ℕ
  regs : Fin R → ℕ
  mem : ℕ → ℕ
  out : List ℕ

/-- The start configuration: pc 0, all registers and memory cells 0, empty output. -/
def initConfig (R : ℕ) : Config R := ⟨0, fun _ => 0, fun _ => 0, []⟩

/-- One step of the program `P` on input tape `inp`, with word size `w` and size parameter `n`.
`none` means that the configuration is halting (a `halt` instruction, or pc past the end). -/
def stepCfg {R : ℕ} (w n : ℕ) (P : List (Instr R)) (inp : ℕ → ℕ) (c : Config R) :
    Option (Config R) :=
  let adv (r : Fin R) (v : ℕ) : Config R :=
    { c with pc := c.pc + 1, regs := Function.update c.regs r v }
  match P[c.pc]? with
  | none => none
  | some Instr.halt => none
  | some (Instr.const r v) => some (adv r (wrap w v))
  | some (Instr.size r) => some (adv r n)
  | some (Instr.input r s) => some (adv r (inp (c.regs s)))
  | some (Instr.add r s t) => some (adv r (wrap w ((c.regs s : ℤ) + (c.regs t : ℤ))))
  | some (Instr.sub r s t) => some (adv r (wrap w ((c.regs s : ℤ) - (c.regs t : ℤ))))
  | some (Instr.mul r s t) => some (adv r (wrap w ((c.regs s : ℤ) * (c.regs t : ℤ))))
  | some (Instr.div r s t) => some (adv r (c.regs s / c.regs t))
  | some (Instr.rem r s t) => some (adv r (c.regs s % c.regs t))
  | some (Instr.band r s t) => some (adv r (c.regs s &&& c.regs t))
  | some (Instr.bor r s t) => some (adv r (c.regs s ||| c.regs t))
  | some (Instr.bxor r s t) => some (adv r (c.regs s ^^^ c.regs t))
  | some (Instr.lt r s t) => some (adv r (if c.regs s < c.regs t then 1 else 0))
  | some (Instr.load r s) => some (adv r (c.mem (c.regs s)))
  | some (Instr.store s t) =>
      some { c with pc := c.pc + 1, mem := Function.update c.mem (c.regs s) (c.regs t) }
  | some (Instr.emit r) => some { c with pc := c.pc + 1, out := c.out ++ [c.regs r] }
  | some (Instr.jmpz r target) =>
      if c.regs r = 0 then some { c with pc := target } else some { c with pc := c.pc + 1 }
  | some (Instr.jmp target) => some { c with pc := target }

/-- `Runs w n P inp c t d`: starting from configuration `c`, the program runs for exactly `t`
steps and reaches the halting configuration `d`. Halting itself costs no step. -/
inductive Runs {R : ℕ} (w n : ℕ) (P : List (Instr R)) (inp : ℕ → ℕ) :
    Config R → ℕ → Config R → Prop
  | halt (c : Config R) : stepCfg w n P inp c = none → Runs w n P inp c 0 c
  | step (c c' d : Config R) (t : ℕ) :
      stepCfg w n P inp c = some c' → Runs w n P inp c' t d → Runs w n P inp c (t + 1) d

/-- Word size for constant `c` at size parameter `n`: `c * ⌈log₂(n+2)⌉` bits. -/
def wordSize (c n : ℕ) : ℕ := c * Nat.clog 2 (n + 2)

/-- Input tape: cell `m` holds the integer `cells m`, written as a word (two's complement mod 2^w). -/
def tapeOf (w : ℕ) (cells : ℕ → ℤ) : ℕ → ℕ := fun m => wrap w (cells m)

/-! ### Problems -/

/-- A problem: a promise on the instance (`valid ν n cells`), and the correctness condition on
the output tape (`Correct w n cells out`), where `w` is the word size. An instance of size `n`
is a sequence of cells of integers; cell layouts are given in each problem below. -/
structure Problem where
  valid : ℝ → ℕ → (ℕ → ℤ) → Prop
  Correct : ℕ → ℕ → (ℕ → ℤ) → List ℕ → Prop

/-- Decision output: the output tape is `[1]` if `Q` holds and `[0]` otherwise. -/
def decisionOut (Q : Prop) (out : List ℕ) : Prop := (Q → out = [1]) ∧ (¬ Q → out = [0])

/-- `Pb` is solved by the program `P` with word-size constant `c` in time `C * n^r` for some
constant `C` (depending on the instance family and on `ν`, not on `n`), for all large `n`:
on every valid instance of size `n`, `P` halts after `t ≤ C n^r` steps with a correct output. -/
def SolvesInTime (Pb : Problem) (ν : ℝ) (c : ℕ) {R : ℕ} (P : List (Instr R)) (r : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ cells : ℕ → ℤ, Pb.valid ν n cells →
    ∃ t : ℕ, (t : ℝ) ≤ C * (n : ℝ) ^ r ∧
      ∃ d : Config R,
        Runs (wordSize c n) n P (tapeOf (wordSize c n) cells) (initConfig R) t d ∧
        Pb.Correct (wordSize c n) n cells d.out

/-- 3SUM. Instance of size n: cells 0, …, n-1 hold the n integers, other cells are 0.
Question: are there three distinct positions i, j, k < n with x_i + x_j + x_k = 0? -/
def threeSumProblem : Problem :=
  { valid := fun ν n cells =>
      (∀ i, i < n → |((cells i : ℤ) : ℝ)| ≤ (n : ℝ) ^ ν) ∧ (∀ i, n ≤ i → cells i = 0)
    Correct := fun _ n cells out =>
      decisionOut (∃ i j k : ℕ, i < n ∧ j < n ∧ k < n ∧ i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        cells i + cells j + cells k = 0) out }

/-- Exact Triangle. Instance of size n: A, B, C have n vertices each; the weight of (a,b) in
AB is cell a*n+b, of (b,c) in BC is cell n*n+b*n+c, of (a,c) in AC is cell 2*n*n+a*n+c.
Question: is there (a,b,c) with w(a,b) + w(b,c) + w(a,c) = 0? -/
def exactTriangleProblem : Problem :=
  { valid := fun ν n cells =>
      (∀ m, m < 3 * n * n → |((cells m : ℤ) : ℝ)| ≤ (n : ℝ) ^ ν) ∧
      (∀ m, 3 * n * n ≤ m → cells m = 0)
    Correct := fun _ n cells out =>
      decisionOut (∃ a b c : ℕ, a < n ∧ b < n ∧ c < n ∧
        cells (a * n + b) + cells (n * n + b * n + c) + cells (2 * n * n + a * n + c) = 0) out }

/-- `minPlusEntry n cells i j v`: `v` is the (min,+) entry at (i,j) of the two n×n matrices
A (cells i*n+k) and B (cells n*n+k*n+j), i.e. the minimum over k of A[i,k] + B[k,j] is `v`. -/
def minPlusEntry (n : ℕ) (cells : ℕ → ℤ) (i j : ℕ) (v : ℤ) : Prop :=
  (∃ k, k < n ∧ v = cells (i * n + k) + cells (n * n + k * n + j)) ∧
  ∀ k, k < n → v ≤ cells (i * n + k) + cells (n * n + k * n + j)

/-- (min,+)-product. Instance of size n: A at cells 0..n*n-1 (row-major), B at n*n..2*n*n-1.
Output: n*n words, entry (i,j) at index i*n+j, each the word of the integer product entry. -/
def minPlusProblem : Problem :=
  { valid := fun ν n cells =>
      (∀ m, m < 2 * n * n → |((cells m : ℤ) : ℝ)| ≤ (n : ℝ) ^ ν) ∧
      (∀ m, 2 * n * n ≤ m → cells m = 0)
    Correct := fun w n cells out =>
      out.length = n * n ∧ ∀ i j, i < n → j < n →
        minPlusEntry n cells i j (decodeInt w (out.getD (i * n + j) 0)) }

/-- Edge relation of the APSP instance: `apspEdge n cells u v = some x` iff u, v < n, the
presence cell u*n+v is nonzero, and the weight cell n*n+u*n+v holds `x`. Absent edges are `none`. -/
def apspEdge (n : ℕ) (cells : ℕ → ℤ) (u v : ℕ) : Option ℤ :=
  if u < n ∧ v < n ∧ cells (u * n + v) ≠ 0 then some (cells (n * n + u * n + v)) else none

/-- `Walk E u v d`: there is a walk from u to v (possibly of length 0) of total weight d.
Walks may repeat vertices. -/
inductive Walk (E : ℕ → ℕ → Option ℤ) : ℕ → ℕ → ℤ → Prop
  | nil (u : ℕ) : Walk E u u 0
  | cons {u v t : ℕ} {x d : ℤ} : E u v = some x → Walk E v t d → Walk E u t (x + d)

/-- APSP. Instance of size n: presence cells 0..n*n-1 (0 = no edge, 1 = edge), weight cells
n*n..2*n*n-1. Promise: no closed walk has negative weight.
Output: 2*n*n words; for the pair (u,v), with I = u*n+v, word 2I is the flag (1 if v is
reachable from u, else 0) and word 2I+1 is the word of the shortest distance (0 if unreachable). -/
def apspProblem : Problem :=
  { valid := fun ν n cells =>
      (∀ m, m < n * n → cells m = 0 ∨ cells m = 1) ∧
      (∀ m, n * n ≤ m → m < 2 * n * n → |((cells m : ℤ) : ℝ)| ≤ (n : ℝ) ^ ν) ∧
      (∀ m, 2 * n * n ≤ m → cells m = 0) ∧
      (∀ u, u < n → ∀ d : ℤ, Walk (apspEdge n cells) u u d → 0 ≤ d)
    Correct := fun w n cells out =>
      out.length = 2 * n * n ∧ ∀ u v, u < n → v < n →
        ((∃ d, Walk (apspEdge n cells) u v d) →
          out.getD (2 * (u * n + v)) 0 = 1 ∧
          Walk (apspEdge n cells) u v (decodeInt w (out.getD (2 * (u * n + v) + 1) 0)) ∧
          ∀ d, Walk (apspEdge n cells) u v d →
            decodeInt w (out.getD (2 * (u * n + v) + 1) 0) ≤ d) ∧
        ((¬ ∃ d, Walk (apspEdge n cells) u v d) → out.getD (2 * (u * n + v)) 0 = 0) }

/-- Index of the weight cell of the edge between vertex i of part p and vertex j of part q
(p < q < k), in the k×k×n×n layout used by `kCliqueZeroProblem`. -/
def kIdx (k n p q i j : ℕ) : ℕ := (p * k + q) * n * n + i * n + j

/-- Total weight of the k-clique with vertex `v p` in part p (parts 0, …, k-1). -/
def cliqueWeight (k n : ℕ) (cells : ℕ → ℤ) (v : ℕ → ℕ) : ℤ :=
  Finset.sum (Finset.range k) (fun p => Finset.sum (Finset.range k) (fun q =>
    if p < q then cells (kIdx k n p q (v p) (v q)) else 0))

/-- Zero-Weight k-Clique on a complete k-partite graph with parts of n vertices. Instance:
the weight of the edge between vertex i of part p and vertex j of part q (p < q) is cell
kIdx k n p q i j; slots with p ≥ q are unused. Question: is there a choice of one vertex per
part with total edge weight 0? -/
def kCliqueZeroProblem (k : ℕ) : Problem :=
  { valid := fun ν n cells =>
      (∀ m, m < k * k * n * n → |((cells m : ℤ) : ℝ)| ≤ (n : ℝ) ^ ν) ∧
      (∀ m, k * k * n * n ≤ m → cells m = 0)
    Correct := fun _ n cells out =>
      decisionOut (∃ v : ℕ → ℕ, (∀ p, p < k → v p < n) ∧ cliqueWeight k n cells v = 0) out }

/-! ### Claims (statements only) -/

/-- Theorem 19: Exact Triangle in O(n^(3 - ε_T)), ε_T = 0.0017, for every constant ν ≥ 1. -/
theorem reading_thm19 :
    ∀ ν : ℝ, 1 ≤ ν → ∃ (c R : ℕ) (P : List (Instr R)), 1 ≤ c ∧
      SolvesInTime exactTriangleProblem ν c P ((3 : ℝ) - (17 : ℝ) / 10000) := sorry

/-- Theorem 22: 3SUM on n integers of absolute value at most n^ν in O(n^1.9992). -/
theorem reading_thm22_3sum :
    ∀ ν : ℝ, 1 ≤ ν → ∃ (c R : ℕ) (P : List (Instr R)), 1 ≤ c ∧
      SolvesInTime threeSumProblem ν c P ((19992 : ℝ) / 10000) := sorry

/-- Theorem 22: (min,+)-product of two n×n integer matrices with entries of absolute value at
most n^ν in O(n^2.99942). -/
theorem reading_thm22_minplus :
    ∀ ν : ℝ, 1 ≤ ν → ∃ (c R : ℕ) (P : List (Instr R)), 1 ≤ c ∧
      SolvesInTime minPlusProblem ν c P ((299942 : ℝ) / 100000) := sorry

/-- Theorem 22: APSP on directed n-vertex graphs with integer weights of absolute value at most
n^ν and no negative cycles in O(n^2.99942). -/
theorem reading_thm22_apsp :
    ∀ ν : ℝ, 1 ≤ ν → ∃ (c R : ℕ) (P : List (Instr R)), 1 ≤ c ∧
      SolvesInTime apspProblem ν c P ((299942 : ℝ) / 100000) := sorry

/-- Corollary 39, Zero-Weight case only: deciding whether some k-clique (one vertex per part)
has total weight 0 in O(n^(k - ε_T ⌊k/3⌋)), ε_T = 0.0017, for every k ≥ 3 and ν ≥ 1. -/
theorem reading_cor39_zero :
    ∀ k : ℕ, 3 ≤ k → ∀ ν : ℝ, 1 ≤ ν → ∃ (c R : ℕ) (P : List (Instr R)), 1 ≤ c ∧
      SolvesInTime (kCliqueZeroProblem k) ν c P
        ((k : ℝ) - (17 : ℝ) / 10000 * ((k / 3 : ℕ) : ℝ)) := sorry

/-!
### Choices and ambiguities (reader C)

Machine model. Word RAM with R constant registers and unbounded memory cells, addressed by words.
Each instruction is one step; instructions are +, -, *, div, rem, bitwise and/or/xor, comparison
`<`, load/store with a register address, input read of one cell, output of one word, conditional
and unconditional jumps, halt. Arithmetic is modulo 2^w on words, so every operation touches O(1)
words. Excluded on purpose: arbitrary-precision arithmetic, shifts by large counts, an instruction
that loops or sorts, reading the whole input in one step, multi-word operands. The only quantity
that grows with n is the word size w(n) = c * ⌈log₂(n+2)⌉; `size` gives n in one step.
The program is a fixed finite list; it does not depend on n, only the word size and the input do.
Weaker than the paper's model is not an issue: any real word RAM instruction can be simulated
by a bounded number of these. Division by 0 (returns 0) and rem by 0 (returns the dividend) are
conventions of Lean's Nat; they are used by no claim in a way that adds power beyond one step.
Empty cells read as 0; a pc past the end halts (junk, but it only adds a halting point).

Word size. `wordSize c n = c * Nat.clog 2 (n+2)`: the constant c ≥ 1 is chosen after ν (it is
existentially quantified inside the claim, after ν). The n+2 avoids n = 0 and 1 giving word size 0
and keeps clog ≥ 1. Since ν is fixed, c can absorb the ν log n + O(1) bits needed to hold n^(ν+1).

Order of quantifiers. For each claim: ∀ ν, then ∃ c, R, P (one program per ν, and one word-size
constant per ν). No uniformity in ν is claimed. For cor39: ∀ k, then ∀ ν, then ∃ c, R, P.

Input layout and integers. An instance is a function `cells : ℕ → ℤ`, cell m holds one integer.
Integers are written as words by `wrap w` (two's complement mod 2^w). With c large enough (depending
on ν), |x| ≤ n^ν is held in one word, since 2^(w-1) ≥ 2 n^(ν+1) for large n. This is the only place
ν affects the word size. Cell layouts are given in each problem definition. The paper says "numbers
of absolute value n^{O(1)}", which the reader takes as n^ν for the given ν.

Time. `t` is the number of executed instructions, with `halt` free. `O(n^r)` means: there is a
constant C (depending on ν, and on k for cor39, but not on n) such that t ≤ C n^r for all instances
of all sufficiently large sizes n (`∀ᶠ n in atTop`); the bound is for the worst case over instances.
The constant C may not depend on the input values; it may depend on the algorithm, which depends on ν.
Exponents are real and n^r is `Real.rpow` with base (n : ℝ) ≥ 1 for large n. Printed decimals:
0.0017 = 17/10000, 1.9992 = 19992/10000, 2.99942 = 299942/100000, and the exponent in cor39 is
k − (17/10000)·⌊k/3⌋, with ⌊k/3⌋ written as the natural number division `k / 3` (exact for ℕ).
Brief note: the paper states 3SUM as n^(2 − ε'/2 + o(1)) with ε' = 0.00175, i.e. about 1.999125 with an
o(1) factor, which is ≤ 1.9992 for large n since the slack is about 0.000075. Similarly the
(min,+)/APSP bound Õ(n^(3 − ε'/3)) with ε'/3 ≈ 0.000583 is 2.999417 + o(1) ≤ 2.99942. The reading
takes the claims as stated in the brief (O(n^exponent)), so the polylogarithmic factors are absorbed.

Promise and junk. 3SUM: only cells < n count; the question uses distinct positions (i ≠ j ≠ k ≠ i),
"three of them" read as three distinct entries. Exact Triangle: cells m with m ≥ 3n² are 0 by the
promise; the three parts are indexed by 0..n-1. (min,+): entry (i,j) is the min over k < n; the
output decodes via `decodeInt`, which is correct because |entry| ≤ 2 n^ν < 2^(w-1) for the chosen c.
APSP: absent edge = presence cell 0 (presence cells must be 0 or 1). "no negative cycles" = every closed
walk has weight ≥ 0 (walks include the empty walk, weight 0). Distances are minima over walks,
which exist and are attained when there are no negative cycles; unreachable pairs have flag 0.
The output decoding of a distance uses `decodeInt`, valid for |distance| < 2^(w-1). Loops u→u are
allowed edges. `Walk` is an inductive relation, so no infimum over ℤ is needed.
Zero-weight k-clique: slots (p,q) with p ≥ q are unused; they are bounded by the same n^ν promise,
which only restricts inputs slightly (the claim is at least as strong with arbitrary slots, since
unused slots can be set by the input). Vertices are numbered 0..n-1 per part.
Junk values. n = 0, 1: the claims are "for all large n" so these do not matter. 0^r: not reached since
n ≥ 2 eventually. ℕ subtraction: avoided in the word semantics (subtraction is done in ℤ then wrapped);
in decodeInt, w - 1 is safe since w ≥ 1 (c ≥ 1, clog ≥ 1). ⌊·⌋₊ is not used; k / 3 is ℕ division.
Division by 0 in `div`/`rem` is only on the word level and gives a deterministic junk value,
which is one instruction and cannot make the claim easier beyond that.

Mathlib names checked: Nat.clog (b n : ℕ) : ℕ, Finset.range, Finset.sum, List.getD, Function.update,
Filter.atTop and ∀ᶠ notation, Int.toNat. The model is defined in this file, not taken from Mathlib.
-/

end Reader3SC
