import Readings.Lat4A

/-!
# A5 paper 4, machine closures: two intermediate machine models (run 2026-12-11T0428Z)

Not trusted: these are the program's own stepping stones between Anthropic's `QL.OracleTuring k Q`
(k + 3 two-way tapes, coins drawn up front, the oracle's answer replaces the query tape) and reader A's
`ReaderLat4A.POTM` (read-only input tape, ONE work tape, a query tape, a fresh coin per `flip`, the
oracle a fresh coin per call). Only the final closure types matter for trust; these definitions only
have to make the proofs go through.

Both models keep reader A's input tape, query tape, state kinds and probability semantics verbatim
(`haltProb`, `haltsWithin`, `outProb` are copied clause by clause), and differ only in the work tapes:

* `NTM Γ`: `K` work tapes, one-way infinite (cells `0, 1, …`, lists, blank beyond the list, a left move at
  cell 0 stays), over the alphabet `Option Γ` (`none` blank), with reader A's `Move`.
* `ZTM Γ`: `K` work tapes, two-way infinite, seen from the head (`ℤ → Option Γ`, cell `0` under the
  head), moved by `SignType`, written as Anthropic's `QL.Turing.step` writes them.
-/

noncomputable section

namespace Machine4

open ReaderLat4A

/-- Read cell `i` of a list tape over `Option Γ` (blank beyond the list). -/
def rd {Γ : Type} (t : List (Option Γ)) (i : ℕ) : Option Γ := (t[i]?).getD none

/-- Write cell `i` of a list tape over `Option Γ` (extending with blanks). -/
def wr {Γ : Type} (t : List (Option Γ)) (i : ℕ) (s : Option Γ) : List (Option Γ) :=
  if i < t.length then t.set i s else t ++ List.replicate (i - t.length) none ++ [s]

/-! ## `NTM`: several one-way work tapes -/

/-- A probabilistic oracle machine as reader A's `POTM`, with `K` one-way work tapes over `Option Γ`. -/
structure NTM (Γ : Type) where
  K : ℕ
  Q : Type
  [fintypeQ : Fintype Q]
  start : Q
  kind : Q → Kind
  /-- symbols under the input head, the work heads and the query head ↦ new state, input move,
  per work tape (symbol written, move), symbol written on the query tape, query move -/
  delta : Q → Sym → (Fin K → Option Γ) → Sym → Q × Move × (Fin K → Option Γ × Move) × Sym × Move
  onFlip : Q → Bool → Q
  onAnswer : Q → Bool → Q

namespace NTM

variable {Γ : Type} (M : NTM Γ)

/-- A configuration (the input is passed separately). -/
structure Cfg where
  q : M.Q
  inHead : ℕ
  work : Fin M.K → List (Option Γ)
  workHead : Fin M.K → ℕ
  qry : List Sym
  qryHead : ℕ

/-- Start state, all heads on cell 0, all tapes blank. -/
def initCfg : M.Cfg := ⟨M.start, 0, fun _ => [], fun _ => 0, [], 0⟩

/-- One ordinary step on input `x`. -/
def stepCompute (x : List Bool) (c : M.Cfg) : M.Cfg :=
  match M.delta c.q (x[c.inHead]?) (fun i => rd (c.work i) (c.workHead i)) (readT c.qry c.qryHead) with
  | (q', mi, w, y, mq) =>
    { q := q', inHead := mi.apply c.inHead,
      work := fun i => wr (c.work i) (c.workHead i) (w i).1,
      workHead := fun i => (w i).2.apply (c.workHead i),
      qry := writeT c.qry c.qryHead y, qryHead := mq.apply c.qryHead }

/-- As `ReaderLat4A.haltProb`. -/
def haltProb (O : StatelessOracle) (x : List Bool) (out : Bool) : ℕ → M.Cfg → ℝ
  | 0, c => haltVal (M.kind c.q) out
  | N + 1, c =>
    match M.kind c.q with
    | .accept => haltVal .accept out
    | .reject => haltVal .reject out
    | .compute => haltProb O x out N (M.stepCompute x c)
    | .flip =>
        (1 / 2) * haltProb O x out N { c with q := M.onFlip c.q false } +
        (1 / 2) * haltProb O x out N { c with q := M.onFlip c.q true }
    | .query =>
        O.prob (tapeContent c.qry) * haltProb O x out N { c with q := M.onAnswer c.q true } +
        (1 - O.prob (tapeContent c.qry)) * haltProb O x out N { c with q := M.onAnswer c.q false }

/-- As `ReaderLat4A.outProb`. -/
def outProb (O : StatelessOracle) (x : List Bool) (out : Bool) : ℝ :=
  ⨆ N : ℕ, M.haltProb O x out N M.initCfg

/-- As `ReaderLat4A.haltsWithin`. -/
def haltsWithin (x : List Bool) : ℕ → M.Cfg → Prop
  | 0, c => (M.kind c.q = .accept) ∨ (M.kind c.q = .reject)
  | N + 1, c =>
    match M.kind c.q with
    | .accept => True
    | .reject => True
    | .compute => haltsWithin x N (M.stepCompute x c)
    | .flip => ∀ b : Bool, haltsWithin x N { c with q := M.onFlip c.q b }
    | .query => ∀ b : Bool, haltsWithin x N { c with q := M.onAnswer c.q b }

end NTM

/-! ## `ZTM`: several two-way work tapes seen from the head -/

/-- A probabilistic oracle machine as reader A's `POTM`, with `K` two-way work tapes over `Option Γ`,
each seen from its head (cell `0` under the head), moved by `SignType` as in Anthropic's `QL.Turing`. -/
structure ZTM (Γ : Type) where
  K : ℕ
  Q : Type
  [fintypeQ : Fintype Q]
  start : Q
  kind : Q → Kind
  delta : Q → Sym → (Fin K → Option Γ) → Sym → Q × Move × (Fin K → Option Γ × SignType) × Sym × Move
  onFlip : Q → Bool → Q
  onAnswer : Q → Bool → Q

namespace ZTM

variable {Γ : Type} (M : ZTM Γ)

/-- A configuration (the input is passed separately). -/
structure Cfg where
  q : M.Q
  inHead : ℕ
  work : Fin M.K → ℤ → Option Γ
  qry : List Sym
  qryHead : ℕ

/-- Start state, heads on cell 0, all tapes blank. -/
def initCfg : M.Cfg := ⟨M.start, 0, fun _ _ => none, [], 0⟩

/-- One ordinary step on input `x`; a work tape is written and moved as `QL.Turing.step` does. -/
def stepCompute (x : List Bool) (c : M.Cfg) : M.Cfg :=
  match M.delta c.q (x[c.inHead]?) (fun i => c.work i 0) (readT c.qry c.qryHead) with
  | (q', mi, w, y, mq) =>
    { q := q', inHead := mi.apply c.inHead,
      work := fun i z => Function.update (c.work i) 0 (w i).1 (z + ((w i).2 : ℤ)),
      qry := writeT c.qry c.qryHead y, qryHead := mq.apply c.qryHead }

/-- As `ReaderLat4A.haltProb`. -/
def haltProb (O : StatelessOracle) (x : List Bool) (out : Bool) : ℕ → M.Cfg → ℝ
  | 0, c => haltVal (M.kind c.q) out
  | N + 1, c =>
    match M.kind c.q with
    | .accept => haltVal .accept out
    | .reject => haltVal .reject out
    | .compute => haltProb O x out N (M.stepCompute x c)
    | .flip =>
        (1 / 2) * haltProb O x out N { c with q := M.onFlip c.q false } +
        (1 / 2) * haltProb O x out N { c with q := M.onFlip c.q true }
    | .query =>
        O.prob (tapeContent c.qry) * haltProb O x out N { c with q := M.onAnswer c.q true } +
        (1 - O.prob (tapeContent c.qry)) * haltProb O x out N { c with q := M.onAnswer c.q false }

/-- As `ReaderLat4A.outProb`. -/
def outProb (O : StatelessOracle) (x : List Bool) (out : Bool) : ℝ :=
  ⨆ N : ℕ, M.haltProb O x out N M.initCfg

/-- As `ReaderLat4A.haltsWithin`. -/
def haltsWithin (x : List Bool) : ℕ → M.Cfg → Prop
  | 0, c => (M.kind c.q = .accept) ∨ (M.kind c.q = .reject)
  | N + 1, c =>
    match M.kind c.q with
    | .accept => True
    | .reject => True
    | .compute => haltsWithin x N (M.stepCompute x c)
    | .flip => ∀ b : Bool, haltsWithin x N { c with q := M.onFlip c.q b }
    | .query => ∀ b : Bool, haltsWithin x N { c with q := M.onAnswer c.q b }

end ZTM

end Machine4
