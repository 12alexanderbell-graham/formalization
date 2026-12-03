import Mathlib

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
