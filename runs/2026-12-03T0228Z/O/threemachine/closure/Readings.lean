import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)

/-!
# Reader A: polynomial-time scheduling on three identical machines (O131)

Instances are explicit edge lists on the vertex set `{1, …, n}`; schedules are lists of slots;
algorithms are Mathlib's bundled stack Turing machines `Turing.FinTM2` with the time-bounded
computability notions `Turing.TM2ComputableInTime` and `Turing.TM2ComputableInPolyTime`
over the binary alphabet `Bool`.
-/

namespace ReaderA

/-! ### The combinatorial problem -/

/-- Raw input of the optimization problem: `n` and an explicitly listed set of arcs. -/
structure OptInput where
  n : ℕ
  edges : List (ℕ × ℕ)

/-- A valid optimization input: `n ≥ 1`, every arc joins vertices of `{1, …, n}`, and the
digraph is acyclic (no vertex reaches itself along a nonempty directed path). -/
def OptInput.Valid (I : OptInput) : Prop :=
  1 ≤ I.n ∧ (∀ e ∈ I.edges, 1 ≤ e.1 ∧ e.1 ≤ I.n ∧ 1 ≤ e.2 ∧ e.2 ≤ I.n) ∧
    ∀ v, ¬ Relation.TransGen (fun a b => (a, b) ∈ I.edges) v v

/-- Raw input of the decision problem: the graph and an integer deadline `T`. -/
structure DecInput where
  graph : OptInput
  T : ℕ

/-- A valid decision input: valid graph and `1 ≤ T ≤ n`. -/
def DecInput.Valid (I : DecInput) : Prop :=
  I.graph.Valid ∧ 1 ≤ I.T ∧ I.T ≤ I.graph.n

/-- `s` is a feasible schedule for the graph: `s = [τ(1), …, τ(n)]`, slots are `≥ 1`, each
slot is used by at most three jobs, and `τ(u) < τ(v)` for every arc `(u, v)`. -/
def IsFeasibleSchedule (I : OptInput) (s : List ℕ) : Prop :=
  s.length = I.n ∧ (∀ x ∈ s, 1 ≤ x) ∧ (∀ t : ℕ, s.count t ≤ 3) ∧
    ∀ (i j : ℕ) (hi : i < s.length) (hj : j < s.length),
      (i + 1, j + 1) ∈ I.edges → s[i] < s[j]

/-- All jobs finish by `T` (makespan `≤ T`; slot `t` is the interval `[t-1, t)`). -/
def FinishesBy (s : List ℕ) (T : ℕ) : Prop := ∀ x ∈ s, x ≤ T

/-- Feasible for the decision problem: `τ : V → {1, …, T}` with the constraints above. -/
def IsFeasibleWithDeadline (I : DecInput) (s : List ℕ) : Prop :=
  IsFeasibleSchedule I.graph s ∧ FinishesBy s I.T

/-- Minimum makespan: `s` is feasible and finishes by every deadline that some feasible
schedule meets (written without `max`, `sSup` or subtraction). -/
def IsOptimalSchedule (I : OptInput) (s : List ℕ) : Prop :=
  IsFeasibleSchedule I s ∧
    ∀ s' : List ℕ, IsFeasibleSchedule I s' → ∀ T : ℕ, FinishesBy s' T → FinishesBy s T

/-! ### Binary encodings -/

/-- Self-delimiting binary code of a natural number: each bit `b` of the standard binary code
(`Computability.encodeNat`) becomes `[true, b]`, and the number ends with `[false, false]`. -/
def encNat (m : ℕ) : List Bool :=
  ((Computability.encodeNat m).flatMap fun b => [true, b]) ++ [false, false]

/-- Code of a list of naturals: concatenation of the codes of its entries. -/
def encNats (l : List ℕ) : List Bool := l.flatMap encNat

/-- The arcs as the flat list `u₁, v₁, u₂, v₂, …`. -/
def flatEdges (E : List (ℕ × ℕ)) : List ℕ := E.flatMap fun e => [e.1, e.2]

/-- Optimization input code: `n`, then the arcs. -/
def encOpt (I : {I : OptInput // I.Valid}) : List Bool :=
  encNats (I.1.n :: flatEdges I.1.edges)

/-- Decision input code: `n`, `T`, then the arcs. -/
def encDec (I : {I : DecInput // I.Valid}) : List Bool :=
  encNats (I.1.graph.n :: I.1.T :: flatEdges I.1.graph.edges)

/-- Output code of a schedule `[τ(1), …, τ(n)]`. -/
def encSched (s : List ℕ) : List Bool := encNats s

/-- Output code of "infeasible" (`none`) or "feasible, with this schedule" (`some s`). -/
def encAnswer : Option (List ℕ) → List Bool
  | none => [false]
  | some s => true :: encSched s

/-- Output code of a yes/no answer. -/
def encBool (b : Bool) : List Bool := [b]

/-- Running-time bound `O((L + 2) ^ 150020)` on the input length `L` (for all `L`, which is
equivalent here since `(L + 2) ^ 150020 ≥ 1`). -/
def BoundedByExplicit (time : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, ∀ L : ℕ, time L ≤ C * (L + 2) ^ 150020

/-! ### Claims -/

/-- Theorem 1.1, optimization part: one machine maps every valid input to a feasible schedule
of minimum makespan, in polynomial time. -/
theorem reading_main_optimization :
    ∃ f : {I : OptInput // I.Valid} → List ℕ, (∀ I, IsOptimalSchedule I.1 (f I)) ∧
      Nonempty (Turing.TM2ComputableInPolyTime encOpt encSched f) := sorry

/-- Theorem 1.1, decision part: one machine, given also `1 ≤ T ≤ n`, answers `none` exactly when
no feasible schedule with deadline `T` exists, and otherwise returns such a schedule, in
polynomial time. -/
theorem reading_main_decision :
    ∃ g : {I : DecInput // I.Valid} → Option (List ℕ),
      (∀ I, (g I = none ↔ ¬ ∃ s, IsFeasibleWithDeadline I.1 s)) ∧
      (∀ I s, g I = some s → IsFeasibleWithDeadline I.1 s) ∧
      Nonempty (Turing.TM2ComputableInPolyTime encDec encAnswer g) := sorry

/-- Theorem 1.1, running-time bound: both tasks in `O((L + 2) ^ 150020)` steps. -/
theorem reading_main_time_bound :
    (∃ f : {I : OptInput // I.Valid} → List ℕ, (∀ I, IsOptimalSchedule I.1 (f I)) ∧
      ∃ M : Turing.TM2ComputableInTime encOpt encSched f, BoundedByExplicit M.time) ∧
    (∃ g : {I : DecInput // I.Valid} → Option (List ℕ),
      (∀ I, (g I = none ↔ ¬ ∃ s, IsFeasibleWithDeadline I.1 s)) ∧
      (∀ I s, g I = some s → IsFeasibleWithDeadline I.1 s) ∧
      ∃ M : Turing.TM2ComputableInTime encDec encAnswer g, BoundedByExplicit M.time) := sorry

/-- Introduction: the decision problem `P3 | prec, p_j = 1 | C_max` (deadline version) is in P. -/
theorem reading_decision_in_P :
    ∃ g : {I : DecInput // I.Valid} → Bool,
      (∀ I, g I = true ↔ ∃ s, IsFeasibleWithDeadline I.1 s) ∧
      Nonempty (Turing.TM2ComputableInPolyTime encDec encBool g) := sorry

end ReaderA

/-
AMBIGUITIES AND CHOICES (Reader A)

1. Input. "Explicitly listed DAG on V = {1, …, n}": a number `n` and a list of arcs `(u, v)`
   with `1 ≤ u, v ≤ n` (repetitions allowed in the list), acyclic in the sense that the
   transitive closure of the arc relation is irreflexive. Decision input adds `T` with
   `1 ≤ T ≤ n`. The algorithm is only required on valid inputs: the functions are defined on
   the subtypes of valid inputs, and the machine's behaviour on other strings is unconstrained
   (validity of the input is not part of what is decided).
2. Schedule. `τ` is the list `[τ(1), …, τ(n)]`; job `i + 1` sits at list index `i` (no ℕ
   subtraction). "Each value taken at most three times" is `List.count t s ≤ 3` for every `t`.
   For the optimization problem slots range over all `t ≥ 1` (no deadline); for the decision
   problem `1 ≤ τ ≤ T`. Machines are identical, so machine assignment is not recorded (any
   slot with at most three jobs can be assigned); the excerpt's argument that real start
   times do not help is not formalized.
3. Makespan = last completion time = largest slot used. "Minimum makespan" is written as:
   `s` finishes by every `T` that some feasible schedule finishes by; this avoids `max`,
   `List.maximum` and `sSup`.
4. Machine model. Mathlib's `Turing.FinTM2` (finitely many stacks over finite alphabets, finite
   control) with `Turing.TM2ComputableInTime` / `Turing.TM2ComputableInPolyTime`; input and
   output alphabets are `Bool` (via the `Equiv` fields of `TM2ComputableAux`). Steps are
   counted by Mathlib's `TM2OutputsInTime`: number of applications of `TM2.step`, at most
   `time (input length)`. Differences from "deterministic multitape Turing machine": stacks
   instead of tapes (a tape is two stacks, constant overhead), one `TM2.step` executes a
   whole statement of a function label (constant-bounded work per step, as Mathlib's file
   comment notes), and Mathlib's halting convention requires the final configuration to have
   the output on the output stack, all other stacks empty and the internal variable equal to
   the initial state. These change step counts by at most constant factors, so the
   exponent is unaffected only up to such simulations; I state the bound literally in the
   TM2 model.
5. Encoding and L. Each natural number is written in binary (`Computability.encodeNat`), each
   bit doubled as `[true, b]` and terminated by `[false, false]`, making the code
   self-delimiting; the input is `n`, (`T`,) `u₁, v₁, u₂, v₂, …`. `L` is the length of this Bool
   list, which is within a constant factor of any reasonable "total binary input length",
   and `(c L + 2) ^ k ≤ c ^ k (L + 2) ^ k`, so the explicit bound is encoding-robust up to the
   constant. Outputs: a schedule by the same code; the decision answer as `[false]` for
   infeasible and `true ::` code of a schedule for feasible; the yes/no answer as `[b]`.
6. "Constructs a feasible schedule of minimum makespan": there exists a function `f` choosing an
   optimal schedule for each input and a TM2 machine computing exactly `f` (Mathlib's notions
   compute functions, so the machine's choice among optimal schedules is the function `f`).
   "Decides feasibility exactly and returns a schedule whenever affirmative": the answer is
   `none` iff no feasible schedule exists, and any `some s` answer is a feasible schedule.
7. "O((L+2)^150020) steps": `∃ C, ∀ L, time L ≤ C * (L + 2) ^ 150020`. The optimization and
   decision parts are also stated with an unspecified polynomial (`TM2ComputableInPolyTime`),
   which loses the exponent; the explicit bound is the separate theorem
   `reading_main_time_bound`. "Uniform": a single machine for all inputs (all `n`).
8. "In P": the Bool-valued feasibility predicate on valid decision inputs is computable in
   polynomial time (`TM2ComputableInPolyTime`). Promise problem: inputs that are not valid
   encodings are ignored.
9. Triviality check: with mere computability (no time bound) every claim would be trivially
   true by finite search over `{1, …, n}ⁿ`; all four statements here carry a time bound
   (polynomial or explicit), so none is trivial.
-/

end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)

namespace ReaderB

/-! ## A deterministic multitape Turing machine model (own definition) -/

inductive Dir
  | left
  | stay
  | right

def Dir.toInt : Dir → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- A deterministic multitape Turing machine with `k + 2` two-way infinite tapes
(tape `0` carries the input, tape `1` carries the output), finite state set `Q`,
and the tape alphabet `Fin (m + 3)`: symbol `0` is blank, `1` stands for the bit `false`,
`2` for the bit `true`. `δ q a = none` means halt. -/
structure MTM where
  k : ℕ
  m : ℕ
  Q : Type
  [fintypeQ : Fintype Q]
  q0 : Q
  δ : Q → (Fin (k + 2) → Fin (m + 3)) → Option (Q × (Fin (k + 2) → Fin (m + 3) × Dir))

structure Cfg (M : MTM) where
  q : M.Q
  tape : Fin (M.k + 2) → ℤ → Fin (M.m + 3)
  head : Fin (M.k + 2) → ℤ

def Cfg.step {M : MTM} (c : Cfg M) : Option (Cfg M) :=
  match M.δ c.q (fun i => c.tape i (c.head i)) with
  | none => none
  | some (q', act) =>
    some ⟨q', fun i => Function.update (c.tape i) (c.head i) (act i).1,
      fun i => c.head i + (act i).2.toInt⟩

def sym (m : ℕ) (b : Bool) : Fin (m + 3) := if b then 2 else 1

/-- The input on cells `0, …, |w|-1`, blank elsewhere. -/
def inputTape (m : ℕ) (w : List Bool) : ℤ → Fin (m + 3) := fun j =>
  if j < 0 then 0 else
    match w[j.toNat]? with
    | some b => sym m b
    | none => 0

def Cfg.init (M : MTM) (w : List Bool) : Cfg M :=
  ⟨M.q0, fun i => if i = 0 then inputTape M.m w else fun _ => 0, fun _ => 0⟩

def stepN (M : MTM) (c : Cfg M) : ℕ → Option (Cfg M)
  | 0 => some c
  | t + 1 => (stepN M c t).bind Cfg.step

/-- The output tape (tape `1`) holds exactly the word `out` from cell `0`, then a blank. -/
def OutputIs {M : MTM} (c : Cfg M) (out : List Bool) : Prop :=
  (∀ (i : ℕ) (h : i < out.length), c.tape 1 (i : ℤ) = sym M.m out[i]) ∧
    c.tape 1 (out.length : ℤ) = 0

/-- On input `w`, `M` halts after exactly `t` steps with output `out`. -/
def Computes (M : MTM) (w : List Bool) (out : List Bool) (t : ℕ) : Prop :=
  ∃ c : Cfg M, stepN M (Cfg.init M w) t = some c ∧ c.step = none ∧ OutputIs c out

/-- `M` halts within `C * (|w| + 2) ^ k` steps on every input in `inputs`. -/
def TimeBounded (M : MTM) (inputs : Set (List Bool)) (C k : ℕ) : Prop :=
  ∀ w ∈ inputs, ∃ (t : ℕ) (out : List Bool), t ≤ C * (w.length + 2) ^ k ∧ Computes M w out t

/-! ## The scheduling problem -/

/-- Instance: `V = {1..n}`, `n ≥ 1`, edge list on `V`, acyclic. -/
def ValidDAG (n : ℕ) (E : List (ℕ × ℕ)) : Prop :=
  1 ≤ n ∧ (∀ e ∈ E, 1 ≤ e.1 ∧ e.1 ≤ n ∧ 1 ≤ e.2 ∧ e.2 ≤ n) ∧
    ∀ v : ℕ, ¬ Relation.TransGen (fun a b => (a, b) ∈ E) v v

/-- Decision instance: also `1 ≤ T ≤ n`. -/
def ValidDec (n : ℕ) (E : List (ℕ × ℕ)) (T : ℕ) : Prop := ValidDAG n E ∧ 1 ≤ T ∧ T ≤ n

/-- Schedule `τ` (only its values on `1..n` matter): slots `≥ 1`, at most three jobs per slot,
`τ u < τ v` on edges. -/
def IsSchedule (n : ℕ) (E : List (ℕ × ℕ)) (τ : ℕ → ℕ) : Prop :=
  (∀ v ∈ Finset.Icc 1 n, 1 ≤ τ v) ∧
  (∀ t : ℕ, ((Finset.Icc 1 n).filter (fun v => τ v = t)).card ≤ 3) ∧
  (∀ e ∈ E, τ e.1 < τ e.2)

/-- Makespan: the last occupied slot (`n ≥ 1` in all uses, so the sup is over a nonempty set). -/
def makespan (n : ℕ) (τ : ℕ → ℕ) : ℕ := (Finset.Icc 1 n).sup τ

def MeetsDeadline (n T : ℕ) (τ : ℕ → ℕ) : Prop := ∀ v ∈ Finset.Icc 1 n, τ v ≤ T

def IsMinSchedule (n : ℕ) (E : List (ℕ × ℕ)) (τ : ℕ → ℕ) : Prop :=
  IsSchedule n E τ ∧ ∀ σ : ℕ → ℕ, IsSchedule n E σ → makespan n τ ≤ makespan n σ

def Feasible (n : ℕ) (E : List (ℕ × ℕ)) (T : ℕ) : Prop :=
  ∃ τ : ℕ → ℕ, IsSchedule n E τ ∧ MeetsDeadline n T τ

/-! ## Binary encodings (prefix-free) -/

/-- Self-delimiting binary code of a natural number: each bit of the binary expansion doubled,
then the terminator `01`. Length `2 * (log₂ n + 1) + 2` for `n ≥ 1`. -/
def encNat (n : ℕ) : List Bool := n.bits.flatMap (fun b => [b, b]) ++ [false, true]

def encDAG (n : ℕ) (E : List (ℕ × ℕ)) : List Bool :=
  encNat n ++ encNat E.length ++ E.flatMap (fun e => encNat e.1 ++ encNat e.2)

def encDec (n : ℕ) (E : List (ℕ × ℕ)) (T : ℕ) : List Bool := encDAG n E ++ encNat T

/-- Output code of a schedule: the codes of `τ 1, …, τ n` concatenated. -/
def encSched (n : ℕ) (τ : ℕ → ℕ) : List Bool :=
  (List.range n).flatMap (fun i => encNat (τ (i + 1)))

def OptInputs : Set (List Bool) := {w | ∃ n E, ValidDAG n E ∧ w = encDAG n E}
def DecInputs : Set (List Bool) := {w | ∃ n E T, ValidDec n E T ∧ w = encDec n E T}

/-- The language of feasible decision instances (invalid words are not in it). -/
def FeasLang : Set (List Bool) :=
  {w | ∃ n E T, ValidDec n E T ∧ w = encDec n E T ∧ Feasible n E T}

/-- `M` outputs a feasible schedule of minimum makespan on every valid instance
(no time bound). -/
def OptCorrect (M : MTM) : Prop :=
  ∀ n E, ValidDAG n E → ∃ (t : ℕ) (out : List Bool), Computes M (encDAG n E) out t ∧
    ∃ τ, IsMinSchedule n E τ ∧ out = encSched n τ

/-- `M` decides feasibility for every deadline and returns a schedule when feasible:
output `[false]` iff infeasible, else `true :: code of a feasible schedule`. -/
def DecCorrect (M : MTM) : Prop :=
  ∀ n E T, ValidDec n E T → ∃ (t : ℕ) (out : List Bool), Computes M (encDec n E T) out t ∧
    ((out = [false] ∧ ¬ Feasible n E T) ∨
      ∃ τ, IsSchedule n E τ ∧ MeetsDeadline n T τ ∧ out = true :: encSched n τ)

/-- Theorem 1.1, optimization part, without a time bound (true by finite search; the content
is in the time-bounded theorem below). -/
theorem readingOptimization : ∃ M : MTM, OptCorrect M := sorry

/-- Theorem 1.1, decision part, without a time bound. -/
theorem readingDecision : ∃ M : MTM, DecCorrect M := sorry

/-- Theorem 1.1, running time: both tasks in `O((L + 2) ^ 150020)` steps, `L` the input length. -/
theorem readingRunningTime :
    ∃ (M₁ M₂ : MTM) (C : ℕ), OptCorrect M₁ ∧ DecCorrect M₂ ∧
      TimeBounded M₁ OptInputs C 150020 ∧ TimeBounded M₂ DecInputs C 150020 := sorry

/-- Introduction: the decision problem is in P, with all words as inputs. -/
theorem readingDecisionInP :
    ∃ (M : MTM) (C k : ℕ), ∀ w : List Bool, ∃ (t : ℕ) (out : List Bool),
      t ≤ C * (w.length + 2) ^ k ∧ Computes M w out t ∧
      (out = [true] ∨ out = [false]) ∧ (out = [true] ↔ w ∈ FeasLang) := sorry

/-
AMBIGUITIES AND CHOICES

* Machine model: Mathlib's `Turing.TM2`/`FinTM2`/`TM2ComputableInPolyTime` are stack machines
  with a polynomial-time notion that forgets the exponent; none gives the explicit step bound
  O((L+2)^150020) on a MULTITAPE machine, so I defined my own deterministic multitape machine
  (`MTM`): k+2 two-way infinite tapes, finite state type (Fintype), alphabet Fin (m+3) with the
  blank and two bit symbols (extra symbols allowed through m), transition `δ : Q → symbols read →
  Option (new state, per-tape write and move in {left, stay, right})`, none = halt. Input on
  tape 0 from cell 0, other tapes blank, heads at 0; output read from tape 1 from cell 0 up to the
  first blank (`OutputIs`, a relation, so no junk decoding). Steps = number of transitions applied
  before the halting configuration (the halting detection itself, ±1, is absorbed by C).
* Input encoding: DAG as `encNat n ++ encNat |E| ++ edges` (list of ordered pairs, explicit list),
  decision instance appends `encNat T`. `encNat` is a prefix-free binary code (doubled bits plus
  terminator 01), length Θ(log n); L is the length of this word. Another binary encoding changes L by a
  bounded factor (or log factors if a different arithmetic base were used), which the constant C of
  the O(.) absorbs: (cL+2)^k <= c^k (L+2)^k. The text does not fix an encoding; this is mine.
* O((L+2)^150020): ∃ C : ℕ, steps ≤ C * (L+2)^150020 for every valid input word. Exactly the
  explicit bound is kept (not the class P). Uniform: one machine for all n (M is fixed, inputs vary).
* TWO machines (optimization and decision) instead of one that switches on input format: the
  theorem says "a uniform algorithm ... both tasks". A single machine would need a mode flag, which
  is a harmless change of input format that I did not make. The two machine statements share C.
* Optimization: output is the code of τ(1..n) for a schedule τ of minimum makespan; "constructs"
  and "returns" are as output tape contents. Minimum makespan = no schedule has smaller
  makespan (a minimum exists, no sInf). makespan = Finset.sup over Icc 1 n; n ≥ 1 by ValidDAG so no
  empty-sup junk. Machine behaviour on invalid input words is unconstrained, except in
  `readingDecisionInP` where all words are handled (invalid words rejected).
* The paper allows slots ≥ 1 and values in {1..T}: IsSchedule says τ v ≥ 1, MeetsDeadline says
  τ v ≤ T, together τ : V → {1..T}. "Each value taken at most three times": per t, the number of
  vertices in {1..n} with τ v = t is ≤ 3 (finite filter card, no infinite Nat.card). Precedence τ u < τ v
  on every listed edge. Duplicated edges are harmless. Acyclicity: no vertex reachable from
  itself by TransGen. Loops (u,u) are therefore excluded.
* Decision part: for every ValidDec (1 ≤ T ≤ n) instance: output [false] iff infeasible else
  `true :: code of a feasible schedule meeting T`. Not both: the first disjunct requires infeasible.
* The time-free statements (`readingOptimization`, `readingDecision`) are mathematically trivial by
  finite search (any computable function; sorry here, but easy in principle); the time-bounded
  `readingRunningTime` and `readingDecisionInP` are not. The brief required that mine be not
  trivial: the substantive statements are the TimeBounded ones. `readingDecisionInP` takes the language
  FeasLang ⊆ words, with an arbitrary polynomial (C, k existential), "in P".
* Lost: nothing about the space; Turing-machine alphabet size is arbitrary finite; no claim
  about the 150020 being optimal. The O-constant C is a natural number ≥ 0.
-/

end ReaderB

end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)

/-!
Blind reading C of the excerpt `threemachine.tex` (unit jobs with precedence
constraints on three identical machines: minimum makespan and the deadline decision
problem, with a uniform algorithm running in O((L+2)^150020) steps).
Machines are Mathlib's `Turing.TM2` (stack machines); the excerpt says multitape.
-/

namespace ReaderC

open Turing

/-- An instance: n jobs V = {0, …, n-1} (the excerpt's {1, …, n}), an explicit edge
set E of precedence arcs (u, v) meaning u must precede v, and an integer T (the
deadline; used by the decision problem). -/
structure Inst where
  n : ℕ
  E : Finset (Fin n × Fin n)
  T : ℕ

/-- No directed cycle: no vertex reaches itself through a nonempty path of arcs. -/
def IsAcyclic (I : Inst) : Prop :=
  ∀ v : Fin I.n, ¬ Relation.TransGen (fun a b : Fin I.n => (a, b) ∈ I.E) v v

/-- The valid instances: at least one job, an acyclic precedence graph, and a deadline with
1 ≤ T ≤ n. (The optimization part ignores T, but the same input type is used.) -/
def ValidInst (I : Inst) : Prop :=
  1 ≤ I.n ∧ IsAcyclic I ∧ 1 ≤ I.T ∧ I.T ≤ I.n

/-- A schedule: τ(v) is the slot (1-based) of job v. Conditions: slots are at least 1; each
slot value is taken at most three times; τ(u) < τ(v) on every arc (u, v) of E. No upper
bound on slots here (unbounded makespan). -/
def IsSchedule (I : Inst) (τ : Fin I.n → ℕ) : Prop :=
  (∀ v, 1 ≤ τ v) ∧
  (∀ t : ℕ, (Finset.univ.filter (fun v => τ v = t)).card ≤ 3) ∧
  (∀ p ∈ I.E, τ p.1 < τ p.2)

/-- Makespan: the last slot used, i.e. the maximum of τ over the (nonempty) job set. -/
def makespan (I : Inst) (τ : Fin I.n → ℕ) : ℕ :=
  Finset.univ.sup τ

/-- τ is a feasible schedule of minimum makespan: feasible, and no feasible schedule has
a smaller makespan. -/
def IsMinMakespan (I : Inst) (τ : Fin I.n → ℕ) : Prop :=
  IsSchedule I τ ∧ ∀ σ : Fin I.n → ℕ, IsSchedule I σ → makespan I τ ≤ makespan I σ

/-- Feasibility by the deadline T: a feasible schedule with every slot in {1, …, T}. -/
def FeasibleByDeadline (I : Inst) : Prop :=
  ∃ τ : Fin I.n → ℕ, IsSchedule I τ ∧ ∀ v, τ v ≤ I.T

/-- The subtype of valid instances, used as the input type of the algorithms. -/
abbrev ValidInstances : Type := {I : Inst // ValidInst I}

/-- Theorem 1.1, optimization part. There is a function f from valid instances to lists
(the slots τ(v) for v = 0, …, n-1 in order) that outputs a feasible schedule of minimum
makespan, and f is computed in polynomial time by a Turing machine (TM2) under the
encodings encIn (input) and encOut (output). -/
theorem reading_thm_1_1_optimization
    (encIn : ValidInstances → List Bool) (hencIn : Function.Injective encIn)
    (encOut : List ℕ → List Bool) (hencOut : Function.Injective encOut) :
    ∃ f : ValidInstances → List ℕ,
      (∀ I : ValidInstances, ∃ τ : Fin I.1.n → ℕ, List.ofFn τ = f I ∧ IsMinMakespan I.1 τ) ∧
      Nonempty (TM2ComputableInPolyTime encIn encOut f) := sorry

/-- Theorem 1.1, decision part. For every valid instance (including every deadline T),
f decides feasibility by the deadline exactly (none iff infeasible) and returns a
feasible schedule within the deadline whenever the answer is affirmative; f is computed
in polynomial time. -/
theorem reading_thm_1_1_decision
    (encIn : ValidInstances → List Bool) (hencIn : Function.Injective encIn)
    (encOut : Option (List ℕ) → List Bool) (hencOut : Function.Injective encOut) :
    ∃ f : ValidInstances → Option (List ℕ),
      (∀ I : ValidInstances, f I = none ↔ ¬ FeasibleByDeadline I.1) ∧
      (∀ (I : ValidInstances) (l : List ℕ), f I = some l →
        ∃ τ : Fin I.1.n → ℕ, List.ofFn τ = l ∧ IsSchedule I.1 τ ∧ ∀ v, τ v ≤ I.1.T) ∧
      Nonempty (TM2ComputableInPolyTime encIn encOut f) := sorry

/-- The introduction's "resolves the polynomial-time side": the decision problem (given
an instance, is it feasible by its deadline?) is in P: some polynomial-time TM decides it. -/
theorem reading_decision_in_P
    (encIn : ValidInstances → List Bool) (hencIn : Function.Injective encIn)
    (encBool : Bool → List Bool) (hencBool : Function.Injective encBool) :
    ∃ f : ValidInstances → Bool,
      (∀ I : ValidInstances, f I = true ↔ FeasibleByDeadline I.1) ∧
      Nonempty (TM2ComputableInPolyTime encIn encBool f) := sorry

/-- Running-time bound for the optimization part: one machine (uniform, not depending on
n) computes f in at most c * (L + 2)^150020 steps, where L is the length of the input
encoding of the instance. -/
theorem reading_time_bound_optimization
    (encIn : ValidInstances → List Bool) (hencIn : Function.Injective encIn)
    (encOut : List ℕ → List Bool) (hencOut : Function.Injective encOut) :
    ∃ f : ValidInstances → List ℕ,
      (∀ I : ValidInstances, ∃ τ : Fin I.1.n → ℕ, List.ofFn τ = f I ∧ IsMinMakespan I.1 τ) ∧
      ∃ h : TM2ComputableInTime encIn encOut f, ∃ c : ℕ,
        ∀ L : ℕ, h.time L ≤ c * (L + 2) ^ 150020 := sorry

/-- Running-time bound for the decision part, in the same form. -/
theorem reading_time_bound_decision
    (encIn : ValidInstances → List Bool) (hencIn : Function.Injective encIn)
    (encOut : Option (List ℕ) → List Bool) (hencOut : Function.Injective encOut) :
    ∃ f : ValidInstances → Option (List ℕ),
      (∀ I : ValidInstances, f I = none ↔ ¬ FeasibleByDeadline I.1) ∧
      (∀ (I : ValidInstances) (l : List ℕ), f I = some l →
        ∃ τ : Fin I.1.n → ℕ, List.ofFn τ = l ∧ IsSchedule I.1 τ ∧ ∀ v, τ v ≤ I.1.T) ∧
      ∃ h : TM2ComputableInTime encIn encOut f, ∃ c : ℕ,
        ∀ L : ℕ, h.time L ≤ c * (L + 2) ^ 150020 := sorry

end ReaderC

/-!
## Ambiguities and choices (reader C, threemachine)

1. Input encoding. An instance is a structure `Inst` (n, an explicit edge Finset E of
   Fin n × Fin n, and T). Validity (`ValidInst`) is a predicate: n ≥ 1, E acyclic (no
   vertex reaches itself by a nonempty path), 1 ≤ T ≤ n. The binary encoding is a
   PARAMETER `encIn : ValidInstances → List Bool` with `Function.Injective encIn`; I did
   not fix a concrete encoding. The time bound is then relative to the length of that
   encoding. A different encoding changes L, and (L+2)^150020 is not robust under a
   polynomial change of L, so the explicit exponent is encoding-dependent in a way the
   poly-time statements are not. A "reasonable" encoding is assumed but not encoded;
   an unnatural encoding can make the TM-computability clause easier or harder to meet.
   This is the answer to "how you encode", with the parameter as the loss.

2. Vertices are Fin n (0-based), the excerpt's {1, …, n}; slots are ℕ values with the
   excerpt's convention τ ≥ 1 (slot t is [t-1, t)). The excerpt's slots are 1..T; the
   unbounded schedule uses all ℕ values ≥ 1 with the capacity condition.

3. Feasibility: `IsSchedule` encodes "each value at most three times" with
   Finset.card of the fiber over every t ∈ ℕ (finite since Fin n); precedence is
   τ(u) < τ(v) on every arc. Nonnegative real start times (excerpt's remark) are not
   modeled; the remark is a claim in the excerpt, not a separate theorem, and I did not
   encode it.

4. Makespan: `Finset.univ.sup τ`. Junk value: for n = 0 this is 0, but ValidInst requires
   n ≥ 1, so the value is the real maximum in every statement that uses it.

5. "Minimum makespan": `IsMinMakespan` = feasible, and makespan ≤ the makespan of every
   feasible schedule (over all of ℕ-valued τ). This quantifies over all feasible
   schedules, not just those within a horizon. Existence of a minimum is not proved; the
   statement asserts the algorithm's output is minimum.

6. Decision: `FeasibleByDeadline I` = a feasible schedule with all values ≤ I.T, and the
   deadline is part of the instance (so "every deadline" is every valid instance). The
   decision part's Option output: none for infeasible, some l for feasible, with l
   the list of slot values of a schedule within the deadline.

7. Algorithm model: `TM2ComputableInPolyTime` and `TM2ComputableInTime` from Mathlib
   (Turing.TM2 with FinTM2; input/output encodings as lists over Bool via `ea`/`eb`).
   Mathlib's TM2 has finitely many stacks, not tapes. The excerpt says "deterministic
   multitape Turing machine". Multi-stack and multitape machines are polynomially
   equivalent, but the exact step bound with exponent 150020 is NOT transported across
   the simulation, so this is a loss: the explicit bound is a bound on TM2 steps.
   `TM2OutputsInTime ... m` means "halts in at most m steps", as the excerpt's "steps"
   suggests; a step count is a TM2 step.

8. Uniformity: one FinTM2 machine per function f, not depending on n, and the input
   encoding is a single function on the whole subtype. "Uniform" is encoded this way.

9. Explicit bound: `h.time L ≤ c * (L + 2) ^ 150020` for all L, with a constant c. The
   O((L+2)^150020) is the existence of such c. This is stronger than the poly-time
   version, which uses a Polynomial ℕ bound and hides the exponent.

10. Polynomial-time versions: `TM2ComputableInPolyTime` is used for the optimization,
    decision and "decision in P" statements. Replacing it by the explicit bound loses the
    exponent 150020 (the poly version only says some polynomial). The decision-in-P
    statement uses a Bool output with an injective encoding of Bool.

11. Non-triviality: a merely computable algorithm exists trivially by finite search
    (for a fixed instance, feasible schedules with slots ≤ T form a finite set of
    functions Fin n → {1..T}, and the decision and optimization answers can be found by
    enumerating them). So the statements here require `Nonempty (TM2ComputableInPolyTime …)`
    and the explicit bound `h.time L ≤ c * (L+2)^150020`, which an untimed search does not
    give. The optimization statement's schedules are over all ℕ-valued τ, so its
    minimum is over an infinite set of candidates; a finite search would need a bound on
    the slots first. Neither point is encoded in the statement beyond the time bounds.

12. Junk values avoided: Finset.sup on Fin n is only used with n ≥ 1; the decision output is
    an Option, not a sentinel; the explicit bound is over all L : ℕ (no partial function).

13. Not encoded: the excerpt's claim about real start times (remark in the introduction);
    the comparison with NP-completeness for unbounded numbers of machines; the citation
    claims.
-/

end WrapC
