import Mathlib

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
