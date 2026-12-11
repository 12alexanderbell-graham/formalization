import Closure.A4CTime
import Readings.A3SB

/-!
# A4, reader B, Corollary 39: the reader-B compiler with a clique copy loop (run 2026-12-10T2228Z)

A copy of `A4BProg` (namespace `A4BK`) in which `reloc` reads reader B's clique input, which lists only the blocks
p < q in lexicographic order, into Anthropic's layout of all k² blocks (block p k + q; the blocks p ≥ q stay 0).
Everything else is unchanged. The original module doc follows.


Definitions only. Reader B's machine (`ReaderB3S`) has no registers: memory `ℕ → ℕ`, cell 0 = 0 (the answer
cell), cell 1 = n, the input from cell 2, every scratch value in a cell named by a program constant. Reader B's word
is `w = 2W` bits (`c = 2c'`); Anthropic's words are `W = c' (⌊log₂ n⌋ + 1)` bits, computed at run time.

* `jeq 1 0`: n = 0 halts at once (cell 0 = 0 is the right answer of every decision problem; output problems
  ask nothing).
* bootstrap: cell 0 := 2^j n² = A (beyond every input and output cell), cells 2 … 15 saved at A … A+13; then
  cell 2 = 1, cell 13 = A, cell 14 = 0 (scratch cells 3 … 15 are free).
* W by counting the bits of n; cell 3 = H = 2^W, cell 4 = H − 1, cell 5 = H / 2.
* Anthropic's cell u (a W-bit word) lives at reader cell H + u; its initial memory is written there (n, then the
  input reduced mod 2^W, read from A + i for the first 14 input cells); APSP's fix pass.
* body: one block of 17 instructions per instruction of `P`, every result masked with H − 1.
* exits: decision: cell 0 := 0 / 1; output: sign-extend Anthropic's output words to 2W bits into reader B's output
  cells, with registers only in cells {0, 1, 2, 3, 6, 7, 8, 9}, which are never output cells.
-/

namespace A4BK

open ReaderB3S

/-- `α n^e` input cells; output `none` (decision) or `some g` (`g n²` output words, `g` groups: (min,+) g = 1,
APSP g = 2); `fix`: APSP's absent-edge weights; `j`: 2^j n² is past every input and output cell. -/
structure Shape where
  k : ℕ
  α : ℕ
  e : ℕ
  out : Option ℕ
  fix : Bool
  j : ℕ

def Shape.L (sh : Shape) (n : ℕ) : ℕ := sh.α * n ^ sh.e

def Shape.M (sh : Shape) (n : ℕ) : ℕ := (sh.out.getD 0) * (n * n)

/-- Always jump (cell 14 holds 0). -/
def goto (t : ℕ) : Instr := .jeq 14 14 t

def nop : Instr := .op .add 14 14 14

/-- Reader cell `H + (i mod 2^W)` of Anthropic's name `i` into cell 6 (4 instructions). -/
def addrB (i : Int) : List Instr :=
  [.const 6 i.natAbs, .op (if i < 0 then .sub else .add) 6 14 6, .op .band 6 6 4, .op .add 6 6 3]

def pad (l : List Instr) : List Instr := l ++ List.replicate (17 - l.length) nop

def tgt (S np l : ℕ) : ℕ := if l < np then S + 17 * l else S + 17 * np

def arith (o : Op) (i j k : Int) : List Instr :=
  addrB j ++ [.load 7 6] ++ addrB k ++ [.load 8 6, .op o 9 7 8, .op .band 9 9 4] ++ addrB i ++ [.store 6 9]

def cblock (S np p : ℕ) : EndStatement.Instr → List Instr
  | .one i => pad (addrB i ++ [.store 6 2])
  | .add i j k => pad (arith .add i j k)
  | .sub i j k => pad (arith .sub i j k)
  | .mul i j k => pad (arith .mul i j k)
  | .load i j => pad (addrB j ++ [.load 7 6, .op .add 7 7 3, .load 8 7] ++ addrB i ++ [.store 6 8])
  | .store i j => pad (addrB i ++ [.load 7 6, .op .add 7 7 3] ++ addrB j ++ [.load 8 6, .store 7 8])
  | .bltz i l => pad (addrB i ++ [.load 7 6, .jlt 7 5 (S + 17 * (p + 1)), goto (tgt S np l)])
  | .accept => pad [goto (S + 17 * np + 3)]
  | .reject => pad [goto (S + 17 * np)]

def body (S : ℕ) (P : List EndStatement.Instr) : List Instr :=
  (List.ofFn fun p : Fin P.length => cblock S P.length p (P.get p)).flatten

/-- Bootstrap, from position 1 (`c'` is Anthropic's word-size constant). -/
def boot (sh : Shape) : List Instr :=
  [.op .mul 0 1 1] ++ List.replicate sh.j (.op .add 0 0 0) ++ [.store 0 2, .const 2 1] ++
    ((List.range 13).flatMap fun s => [.op .add 0 0 2, .store 0 (s + 3)]) ++
    [.const 15 13, .op .sub 13 0 15, .const 14 0]

/-- Bits of n into cell 11, at position `q`; then W, H, H − 1, H / 2. -/
def wsize (c' q : ℕ) : List Instr :=
  [.op .add 12 1 14, .const 11 0, .jeq 12 14 (q + 6), .op .shr 12 12 2, .op .add 11 11 2, goto (q + 2),
   .const 12 c', .op .mul 12 12 11, .op .shl 3 2 12, .op .sub 4 3 2, .op .shr 5 3 2]

/-- The pairs p < q of `Fin k` in lexicographic order (reader B's order of blocks). -/
def pairs (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).flatMap fun p => (List.range k).filterMap fun q => if p < q then some (p, q) else none

/-- Copy reader B's block of rank `r` (input indices r n² + i) to Anthropic's block `b` (cells 1 + b n² + i),
at position `q0`; cell 11 = n², cell 12 = r n², cell 0 = 2^W + 1 + b n². -/
def blockK (r b q0 : ℕ) : List Instr :=
  let L := q0 + 7
  [.const 12 r, .op .mul 12 12 11, .const 0 b, .op .mul 0 0 11, .op .add 0 0 3, .op .add 0 0 2, .const 10 0,
   .jlt 10 11 (L + 2), goto (L + 15), .op .add 7 12 10, .const 15 14, .jlt 7 15 (L + 8), .op .add 7 7 2,
   .op .add 7 7 2, goto (L + 9), .op .add 7 7 13, .load 8 7, .op .band 8 8 4, .op .add 9 0 10, .store 9 8,
   .op .add 10 10 2, goto L]

/-- n into Anthropic's cell 0, n² into cell 11, then one copy loop per pair p < q. -/
def reloc (sh : Shape) (q : ℕ) : List Instr :=
  [.op .add 6 3 14, .store 6 1, .op .mul 11 1 1] ++
    ((List.range (pairs sh.k).length).flatMap fun r =>
      let pq := (pairs sh.k).getD r (0, 0)
      blockK r (pq.1 * sh.k + pq.2) (q + 3 + 22 * r))

/-- APSP's fix pass at position `q`: for i < n², if Anthropic's cell 1 + i is 0 then cell 1 + n² + i := 0. -/
def fixB (q : ℕ) : List Instr :=
  [.op .mul 11 1 1, .const 10 0,
   .jlt 10 11 (q + 4), goto (q + 13), .op .add 9 3 10, .op .add 9 9 2, .load 8 9, .jeq 8 14 (q + 9),
   goto (q + 11), .op .add 9 9 11, .store 9 14, .op .add 10 10 2, goto (q + 2)]

def setup (sh : Shape) (c' : ℕ) : List Instr :=
  let b := boot sh
  let q1 := 1 + b.length
  let ws := wsize c' q1
  let q2 := q1 + ws.length
  let rl := reloc sh q2
  let q3 := q2 + rl.length
  b ++ ws ++ rl ++ (if sh.fix then fixB q3 else [])

/-- Start of the body (position 0 is the n = 0 test). -/
def S (sh : Shape) (c' : ℕ) : ℕ := 1 + (setup sh c').length

/-- Sign-extend cell 8 from W to 2W bits (cell 9 scratch), at position `q`. -/
def sext (q : ℕ) : List Instr :=
  [.op .shr 9 3 2, .jlt 8 9 (q + 5), .const 9 0, .op .sub 9 9 3, .op .add 8 8 9]

/-- Exits at `E`: reject (3 instructions; `E + 1` is a halt), accept at `E + 3`. -/
def exits (sh : Shape) (E : ℕ) : List Instr :=
  match sh.out with
  | none => [.const 0 0, .halt, .halt, .const 0 1, .halt]
  | some g =>
    -- cell 6 := H + 1 + L, cell 7 := 2 + 2 n², cell 1 := n², cell 0 := 0; loop over I < n²
    let pre := [Instr.halt, .halt, .halt, .const 6 sh.α] ++ List.replicate sh.e (Instr.op .mul 6 6 1) ++
      [Instr.op .add 6 6 3, .op .add 6 6 2, .op .mul 9 1 1, .op .add 7 9 9, .op .add 7 7 2, .op .add 7 7 2,
       .op .add 1 9 14, .const 0 0]
    let q := E + pre.length
    let one := fun (r : ℕ) (q' : ℕ) =>
      -- group r of index I: source H + 1 + L + g I + r, destination 2 + 2n² + r n² + I
      [Instr.const 9 g, .op .mul 9 9 0, .op .add 9 9 6] ++ List.replicate r (Instr.op .add 9 9 2) ++
        [Instr.load 8 9] ++ sext (q' + 4 + r) ++ [Instr.op .add 9 7 0] ++ List.replicate r (Instr.op .add 9 9 1) ++
        [Instr.store 9 8]
    let blk := fun (r : ℕ) => 4 + r + 5 + 1 + r + 1
    let pos := fun (r : ℕ) => q + 2 + ((List.range r).map blk).sum
    let loopBody := (List.range g).flatMap fun r => one r (pos r)
    pre ++ [.jlt 0 1 (q + 2), .halt] ++ loopBody ++ [.op .add 0 0 2, .jeq 2 2 q]

def prog (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) : List Instr :=
  [.jeq 1 0 (S sh c' + 17 * P.length + 1)] ++ setup sh c' ++ body (S sh c') P ++
    exits sh (S sh c' + 17 * P.length)

/-- The memory invariant: Anthropic's cell `toInt u` (`u < 2^W`) is reader cell `2^W + u`. -/
def Inv (W : ℕ) (m : Int → BitVec W) (mem : ℕ → ℕ) : Prop :=
  ∀ u < 2 ^ W, mem (2 ^ W + u) = (m (BitVec.ofNat W u).toInt).toNat

/-- The constant cells during the body: n, 1, H, H − 1, H / 2, 0. -/
def Regs (W n : ℕ) (mem : ℕ → ℕ) : Prop :=
  mem 1 = n ∧ mem 2 = 1 ∧ mem 3 = 2 ^ W ∧ mem 4 = 2 ^ W - 1 ∧ mem 5 = 2 ^ (W - 1) ∧ mem 14 = 0

/-- Partial runs of reader B's machine: `t` steps, none of them halting. -/
inductive Reach (w : ℕ) (P : List Instr) : Cfg → ℕ → Cfg → Prop
  | refl (c : Cfg) : Reach w P c 0 c
  | step (c c' d : Cfg) (t : ℕ) : ReaderB3S.step w P c = some c' → Reach w P c' t d → Reach w P c (t + 1) d

/-- APSP's input as Anthropic writes it (weights of absent edges 0), from reader B's integer list. -/
def fixList (sh : Shape) (n : ℕ) (xs : List ℤ) (i : ℕ) : ℤ :=
  if sh.fix ∧ n * n ≤ i ∧ i < 2 * (n * n) ∧ xs.getD (i - n * n) 0 = 0 then 0 else xs.getD i 0

/-- What the final memory must hold after Anthropic's run with verdict `v` and memory `m'`. -/
def OutOK (sh : Shape) (W n : ℕ) (v : Bool) (m' : Int → BitVec W) (mem : ℕ → ℕ) : Prop :=
  match sh.out with
  | none => mem 0 = if v then 1 else 0
  | some g => v = true → ∀ I < n * n, ∀ r < g,
      mem (2 + 2 * (n * n) + r * (n * n) + I) = enc (2 * W) (m' ((1 + sh.L n + g * I + r : ℕ) : Int)).toInt

/-- A generous bound on the steps outside the body. -/
def overhead (sh : Shape) (n : ℕ) : ℕ :=
  20 * sh.L n + (if sh.fix then 20 * (n * n) else 0) + 40 * sh.M n + 10 * (Nat.log 2 n + 1) +
    10 * (sh.j + sh.e) + 200

/-- Anthropic's clique input entry `a` (block b = a / n², p = b / k, q = b % k) from reader B's list `xs`. -/
def expand (k n : ℕ) (xs : List ℤ) (a : ℕ) : ℤ :=
  let b := a / (n * n)
  let p := b / k
  let q := b % k
  if p < q then xs.getD ((pairs k).idxOf (p, q) * (n * n) + a % (n * n)) 0 else 0

/-- Steps outside the body for the clique shape. -/
def overheadK (sh : Shape) (n : ℕ) : ℕ :=
  20 * sh.L n + 30 * (sh.k * sh.k) + 10 * (Nat.log 2 n + 1) + 10 * (sh.j + sh.e) + 200

end A4BK
