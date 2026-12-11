import Closure.A4CTime
import Readings.A3SA

/-!
# A4, reader A: the compiler from Anthropic's word RAM to reader A's word RAM (run 2026-12-10T2228Z)

Definitions only. Reader A's machine (`Reader3SA`) has memory only, `n` in cell 0 and the input from cell 1, so at
the start no cell is free. Reader A's word is `w = 2W` (`c = 2c'`, `wordSize c n = c ⌈log₂ (n+2)⌉`); Anthropic's
words are `W = c' ⌈log₂ (n+2)⌉` bits, computed at run time.

* bootstrap: cell 0 := 2^j n² = A in place (`mul 0 0 0`, doublings), cell 1 saved at A, cell 1 := 0 and
  `jlt 1 0`: A = 0 means n = 0, which halts (cell 0 = 0: "no"; output problems ask nothing); else cells 2 … 15 saved
  at A + 1 … A + 14, cell 1 = 1, cell 13 = A, cell 14 = 0; n recovered into cell 2 by counting (m² 2^j < A).
* ⌈log₂ (n+2)⌉ by doubling; cell 3 = H = 2^W, 4 = H − 1, 5 = H / 2.
* Anthropic's cell u (a W-bit word) at reader cell H + u: n, then the input reduced mod 2^W (from A + i for i ≤ 14);
  APSP's fix pass; body of 17-instruction masked blocks (as for reader B).
* exits: decision: cell 0 := 0 / 1. Output: sign-extended words to reader A's cells 1 + r n² + I; a destination
  below 16 is staged at BASE + d (BASE = A + 16); at the end cell 0 := BASE and, for r = 15 … 1,
  `const r r; add r r 0; load r r` puts the staged value into cell r using only cells r and 0.
-/

namespace A4A

open Reader3SA

structure Shape where
  α : ℕ
  e : ℕ
  out : Option ℕ
  fix : Bool
  j : ℕ

def Shape.L (sh : Shape) (n : ℕ) : ℕ := sh.α * n ^ sh.e

def Shape.M (sh : Shape) (n : ℕ) : ℕ := (sh.out.getD 0) * (n * n)

def nop : Instr := .add 14 14 14

def addrA (i : Int) : List Instr :=
  [.const 6 i.natAbs, if i < 0 then .sub 6 14 6 else .add 6 14 6, .band 6 6 4, .add 6 6 3]

def pad (l : List Instr) : List Instr := l ++ List.replicate (17 - l.length) nop

def tgt (S np l : ℕ) : ℕ := if l < np then S + 17 * l else S + 17 * np

def arith (o : ℕ → ℕ → ℕ → Instr) (i j k : Int) : List Instr :=
  addrA j ++ [.load 7 6] ++ addrA k ++ [.load 8 6, o 9 7 8, .band 9 9 4] ++ addrA i ++ [.store 6 9]

def cblock (S np p : ℕ) : EndStatement.Instr → List Instr
  | .one i => pad (addrA i ++ [.store 6 1])
  | .add i j k => pad (arith .add i j k)
  | .sub i j k => pad (arith .sub i j k)
  | .mul i j k => pad (arith .mul i j k)
  | .load i j => pad (addrA j ++ [.load 7 6, .add 7 7 3, .load 8 7] ++ addrA i ++ [.store 6 8])
  | .store i j => pad (addrA i ++ [.load 7 6, .add 7 7 3] ++ addrA j ++ [.load 8 6, .store 7 8])
  | .bltz i l => pad (addrA i ++ [.load 7 6, .jlt 7 5 (S + 17 * (p + 1)), .jmp (tgt S np l)])
  | .accept => pad [.jmp (S + 17 * np + 3)]
  | .reject => pad [.jmp (S + 17 * np)]

def body (S : ℕ) (P : List EndStatement.Instr) : List Instr :=
  (List.ofFn fun p : Fin P.length => cblock S P.length p (P.get p)).flatten

/-- Bootstrap from position 0; `E1` is a halt (the n = 0 exit). -/
def boot (sh : Shape) (E1 : ℕ) : List Instr :=
  let pre := [Instr.mul 0 0 0] ++ List.replicate sh.j (Instr.add 0 0 0) ++ [Instr.store 0 1, .const 1 0]
  let q := pre.length
  pre ++ [.jlt 1 0 (q + 2), .jmp E1, .const 1 1] ++
    ((List.range 14).flatMap fun s => [Instr.add 0 0 1, .store 0 (s + 2)]) ++
    [.const 15 14, .sub 13 0 15, .const 14 0, .const 2 0]

/-- Recover n into cell 2 at position `q`: m := m + 1 while m² 2^j < A. -/
def recov (sh : Shape) (q : ℕ) : List Instr :=
  [Instr.mul 12 2 2] ++ List.replicate sh.j (Instr.add 12 12 12) ++
    [.jlt 12 13 (q + sh.j + 3), .jmp (q + sh.j + 5), .add 2 2 1, .jmp q]

/-- ⌈log₂ (n+2)⌉ into cell 11 at position `q`, then W, H, H − 1, H / 2. -/
def wsize (c' q : ℕ) : List Instr :=
  [.add 15 2 1, .add 15 15 1, .const 11 0, .const 12 1,
   .jlt 12 15 (q + 6), .jmp (q + 9), .add 12 12 12, .add 11 11 1, .jmp (q + 4),
   .const 12 c', .mul 12 12 11, .shl 3 1 12, .sub 4 3 1, .shr 5 3 1]

/-- n into Anthropic's cell 0, L into cell 11, copy loop (input i from A + i if i ≤ 14, else cell 1 + i). -/
def reloc (sh : Shape) (q : ℕ) : List Instr :=
  let pre := [Instr.add 6 3 14, .store 6 2, .const 11 sh.α] ++ List.replicate sh.e (Instr.mul 11 11 2) ++
    [Instr.const 10 0]
  let r := q + pre.length
  pre ++
  [.jlt 10 11 (r + 2), .jmp (r + 14), .const 15 15, .jlt 10 15 (r + 6), .add 7 10 1, .jmp (r + 7),
   .add 7 13 10, .load 8 7, .band 8 8 4, .add 9 3 10, .add 9 9 1, .store 9 8, .add 10 10 1, .jmp r]

/-- APSP's fix pass at position `q`. -/
def fixA (q : ℕ) : List Instr :=
  [.mul 11 2 2, .const 10 0,
   .jlt 10 11 (q + 4), .jmp (q + 12), .add 9 3 10, .add 9 9 1, .load 8 9, .jlt 14 8 (q + 10),
   .add 9 9 11, .store 9 14, .add 10 10 1, .jmp (q + 2)]

/-- Setup after the bootstrap (positions from `q0 = (boot sh E1).length`). -/
def setup (sh : Shape) (c' E1 : ℕ) : List Instr :=
  let b := boot sh E1
  let q1 := b.length
  let rc := recov sh q1
  let q2 := q1 + rc.length
  let ws := wsize c' q2
  let q3 := q2 + ws.length
  let rl := reloc sh q3
  let q4 := q3 + rl.length
  b ++ rc ++ ws ++ rl ++ (if sh.fix then fixA q4 else [])

def sext (q : ℕ) : List Instr :=
  [.shr 9 3 1, .jlt 8 9 (q + 5), .const 9 0, .sub 9 9 3, .add 8 8 9]

/-- One output word: group r of index I (cell 10): source H + 1 + L + g I + r (cell 6 = H + 1 + L), destination
1 + r n² + I (cell 12 = n²), staged at BASE + d (cell 13 = BASE) when d < 16. Starts at position `q`. -/
def outOne (g r q : ℕ) : List Instr :=
  let a := [Instr.const 9 g, .mul 9 9 10, .add 9 9 6] ++ List.replicate r (Instr.add 9 9 1) ++ [Instr.load 8 9]
  let q1 := q + a.length
  let b := sext q1 ++ [Instr.add 9 10 1] ++ List.replicate r (Instr.add 9 9 12)
  let q2 := q1 + b.length
  a ++ b ++ [.const 15 16, .jlt 9 15 (q2 + 4), .store 9 8, .jmp (q2 + 6), .add 9 9 13, .store 9 8]

def outLen (r : ℕ) : ℕ := 3 + r + 1 + 5 + 1 + r + 6

/-- The final unstaging: cell 0 := BASE, then cell r := its staged value for r = 15, …, 1, then halt. -/
def unstage : List Instr :=
  [.add 0 13 14] ++ ((List.range 15).flatMap fun k => [Instr.const (15 - k) (15 - k), .add (15 - k) (15 - k) 0,
    .load (15 - k) (15 - k)]) ++ [.halt]

def exits (sh : Shape) (E : ℕ) : List Instr :=
  match sh.out with
  | none => [.const 0 0, .halt, .halt, .const 0 1, .halt]
  | some g =>
    let pre := [Instr.halt, .halt, .halt, .const 6 sh.α] ++ List.replicate sh.e (Instr.mul 6 6 2) ++
      [Instr.add 6 6 3, .add 6 6 1, .mul 12 2 2, .const 15 16, .add 13 13 15, .const 10 0]
    let q := E + pre.length
    let pos := fun (r : ℕ) => q + 2 + ((List.range r).map outLen).sum
    let loopBody := (List.range g).flatMap fun r => outOne g r (pos r)
    let qe := pos g
    pre ++ [.jlt 10 12 (q + 2), .jmp (qe + 2)] ++ loopBody ++ [.add 10 10 1, .jmp q] ++ unstage

/-- Position layout: setup (from 0) ++ body (at S) ++ exits (at E = S + 17 |P|); the n = 0 halt is E + 1. -/
def S (sh : Shape) (c' : ℕ) : ℕ := (setup sh c' 0).length

def prog (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) : List Instr :=
  setup sh c' (S sh c' + 17 * P.length + 1) ++ body (S sh c') P ++ exits sh (S sh c' + 17 * P.length)

/-- Anthropic's cell `toInt u` (`u < 2^W`) is reader cell `2^W + u`. -/
def Inv (W : ℕ) (m : Int → BitVec W) (mem : ℕ → ℕ) : Prop :=
  ∀ u < 2 ^ W, mem (2 ^ W + u) = (m (BitVec.ofNat W u).toInt).toNat

/-- The constant cells during the body: 1, n, H, H − 1, H / 2, A, 0. -/
def Regs (W n A : ℕ) (mem : ℕ → ℕ) : Prop :=
  mem 1 = 1 ∧ mem 2 = n ∧ mem 3 = 2 ^ W ∧ mem 4 = 2 ^ W - 1 ∧ mem 5 = 2 ^ (W - 1) ∧ mem 13 = A ∧ mem 14 = 0

/-- Partial runs of reader A's machine: `t` steps, none of them halting. -/
inductive Reach (w : ℕ) (P : List Instr) : State → ℕ → State → Prop
  | refl (c : State) : Reach w P c 0 c
  | step (c c' d : State) (t : ℕ) : Reader3SA.step w P c = some c' → Reach w P c' t d → Reach w P c (t + 1) d

/-- APSP's input as Anthropic writes it (weights of absent edges 0), from reader A's cells. -/
def fixF (sh : Shape) (n : ℕ) (f : Fin (sh.L n) → ℤ) (i : ℕ) : ℤ :=
  let g : ℕ → ℤ := fun k => if h : k < sh.L n then f ⟨k, h⟩ else 0
  if sh.fix ∧ n * n ≤ i ∧ i < 2 * (n * n) ∧ g (i - n * n) = 0 then 0 else g i

def OutOK (sh : Shape) (W n : ℕ) (v : Bool) (m' : Int → BitVec W) (mem : ℕ → ℕ) : Prop :=
  match sh.out with
  | none => mem 0 = if v then 1 else 0
  | some g => v = true → ∀ I < n * n, ∀ r < g,
      mem (1 + r * (n * n) + I) = enc (2 * W) (m' ((1 + sh.L n + g * I + r : ℕ) : Int)).toInt

def overhead (sh : Shape) (n : ℕ) : ℕ :=
  20 * sh.L n + (if sh.fix then 20 * (n * n) else 0) + 50 * sh.M n + 10 * (sh.j + 5) * (n + 1) +
    10 * Nat.clog 2 (n + 2) + 10 * (sh.j + sh.e) + 400

end A4A
