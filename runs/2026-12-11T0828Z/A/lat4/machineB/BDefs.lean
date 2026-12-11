import Machine4.Model
import Readings.Lat4B

/-!
# A5 paper 4, reader B's machine closures: definitions (run 2026-12-11T0828Z)

Not trusted: stepping stones between the chain of run 2026-12-11T0428Z (Anthropic's `QL.OracleTuring k Q` →
`Machine4.ZTM` → `Machine4.NTM`, all with reader A's input tape on `List Bool` and reader A's query tape) and reader
B's `ReaderLat4B.OracleTM` (one read-only two-way input tape over reader B's `Sym`, ONE two-way work tape over `Sym`,
a two-way query tape over `Sym`; `ask` sends the query word, blanks the tape and resets its head; `pOut` with fuel).
Only the closure types matter for trust.

* `bEnc`: reader B's words as bit strings, three bits per symbol (`cB`); `decB` reads them back (never a blank), so
  `decB (bEnc w) = w` for every blank-free word (`decB_bEnc`).
* `oA O`: reader B's oracle as an oracle on bit strings (`O.acc ∘ decB`).
* `BTM Γ`: `K` one-way work tapes over `Option Γ` (cells `0, 1, …`, lists, a left move at cell `0` stays, as
  `Machine4.NTM`), with reader B's input tape, query tape, actions and semantics (`next`, `haltsBy`, `pOut` copied
  clause by clause from `ReaderLat4B`).
-/

noncomputable section

namespace Machine4

/-! ## Reader B's symbols as bits -/

/-- Three bits per symbol of reader B. -/
def cB : ReaderLat4B.Sym → List Bool
  | .zero => [false, false, false]
  | .one => [false, false, true]
  | .sep => [false, true, false]
  | .neg => [false, true, true]
  | .blank => [true, false, false]

/-- A word of reader B as a bit string. -/
def bEnc (w : List ReaderLat4B.Sym) : List Bool := w.flatMap cB

/-- Decode one block of three bits; never a blank (blocks starting with `true` read as `zero`). -/
def dec3 : Bool → Bool → Bool → ReaderLat4B.Sym
  | false, false, false => .zero
  | false, false, true => .one
  | false, true, false => .sep
  | false, true, true => .neg
  | true, _, _ => .zero

/-- Decode a bit string block by block (an incomplete last block is dropped). -/
def decB : List Bool → List ReaderLat4B.Sym
  | a :: b :: c :: rest => dec3 a b c :: decB rest
  | _ => []

theorem decB_cB_append (s : ReaderLat4B.Sym) (hs : s ≠ ReaderLat4B.Sym.blank) (l : List Bool) :
    decB (cB s ++ l) = s :: decB l := by
  cases s <;> first | exact absurd rfl hs | rfl

theorem decB_bEnc (w : List ReaderLat4B.Sym) (hw : ReaderLat4B.Sym.blank ∉ w) : decB (bEnc w) = w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    have hs : s ≠ ReaderLat4B.Sym.blank := fun h => hw (h ▸ List.mem_cons_self ..)
    have hw' : ReaderLat4B.Sym.blank ∉ w := fun h => hw (List.mem_cons_of_mem _ h)
    have e : bEnc (s :: w) = cB s ++ bEnc w := by simp only [bEnc, List.flatMap_cons]
    rw [e, decB_cB_append s hs, ih hw']

/-- Reader B's oracle on bit strings: the acceptance probability of the decoded word. -/
def oA (O : ReaderLat4B.StatelessOracle) : ReaderLat4A.StatelessOracle :=
  ⟨fun s => O.acc (decB s), fun _ => O.nonneg _, fun _ => O.le_one _⟩

/-! ## `BTM`: several one-way work tapes, reader B's input tape, query tape and semantics -/

/-- What a `BTM` does in one step (as `ReaderLat4B.Action`, with one written symbol and one move per work tape). -/
inductive BAct (Γ : Type) (K : ℕ) (Q : Type)
  | halt (out : Bool)
  | step (q' : Q) (w : Fin K → Option Γ × ReaderLat4A.Move) (wrQ : ReaderLat4B.Sym) (mI mQ : ReaderLat4B.Mv)
  | flip (k : Bool → Q)
  | ask (k : Bool → Q)

/-- A probabilistic oracle machine as reader B's `OracleTM`, with `K` one-way work tapes over `Option Γ`. -/
structure BTM (Γ : Type) where
  K : ℕ
  Q : Type
  [fintypeQ : Fintype Q]
  init : Q
  /-- state, symbol under the input head, symbols under the work heads, symbol under the query head -/
  δ : Q → ReaderLat4B.Sym → (Fin K → Option Γ) → ReaderLat4B.Sym → BAct Γ K Q

/-- The successor of a configuration (as `ReaderLat4B.Next`). -/
inductive BNext (C : Type)
  | halted (b : Bool)
  | det (c : C)
  | coin (f : Bool → C)
  | ask (u : List ReaderLat4B.Sym) (f : Bool → C)

namespace BTM

variable {Γ : Type} (M : BTM Γ)

/-- A configuration (the input word is passed separately). -/
structure Cfg where
  st : M.Q
  ip : ℤ
  work : Fin M.K → List (Option Γ)
  wh : Fin M.K → ℕ
  qt : ℤ → ReaderLat4B.Sym
  qp : ℤ

/-- Start state, all heads on cell 0, all tapes blank. -/
def initCfg : M.Cfg := ⟨M.init, 0, fun _ => [], fun _ => 0, fun _ => ReaderLat4B.Sym.blank, 0⟩

/-- As `ReaderLat4B.next`; a work tape is read with `rd`, written with `wr` and moved with `Move.apply`
(as `Machine4.NTM.stepCompute`). -/
def next (w : List ReaderLat4B.Sym) (c : M.Cfg) : BNext M.Cfg :=
  match M.δ c.st (ReaderLat4B.inputTape w c.ip) (fun i => rd (c.work i) (c.wh i)) (c.qt c.qp) with
  | .halt b => .halted b
  | .step q' wv b mi mq =>
      .det { st := q', ip := c.ip + mi.val, work := fun i => wr (c.work i) (c.wh i) (wv i).1,
             wh := fun i => (wv i).2.apply (c.wh i), qt := Function.update c.qt c.qp b, qp := c.qp + mq.val }
  | .flip k => .coin (fun b => { c with st := k b })
  | .ask k => .ask (ReaderLat4B.wordFrom c.qt)
      (fun b => { c with st := k b, qt := fun _ => ReaderLat4B.Sym.blank, qp := 0 })

/-- As `ReaderLat4B.haltsBy`. -/
def haltsBy (w : List ReaderLat4B.Sym) : ℕ → M.Cfg → Prop
  | 0, c => match M.next w c with
      | .halted _ => True
      | _ => False
  | f + 1, c => match M.next w c with
      | .halted _ => True
      | .det c' => haltsBy w f c'
      | .coin g => haltsBy w f (g true) ∧ haltsBy w f (g false)
      | .ask _ g => haltsBy w f (g true) ∧ haltsBy w f (g false)

/-- As `ReaderLat4B.pOut`. -/
def pOut (w : List ReaderLat4B.Sym) (O : List ReaderLat4B.Sym → ℝ) (target : Bool) : ℕ → M.Cfg → ℝ
  | 0, c => match M.next w c with
      | .halted b => if b = target then 1 else 0
      | _ => 0
  | f + 1, c => match M.next w c with
      | .halted b => if b = target then 1 else 0
      | .det c' => pOut w O target f c'
      | .coin g => (pOut w O target f (g true) + pOut w O target f (g false)) / 2
      | .ask u g => O u * pOut w O target f (g true) + (1 - O u) * pOut w O target f (g false)

end BTM

end Machine4
