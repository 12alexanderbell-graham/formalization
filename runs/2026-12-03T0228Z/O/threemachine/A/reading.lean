import Mathlib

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
