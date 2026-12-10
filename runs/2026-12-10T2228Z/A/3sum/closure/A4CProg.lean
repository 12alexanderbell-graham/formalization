import EndStatement
import Readings.A3SC

/-!
# A4, reader C: the compiler from Anthropic's word RAM to reader C's word RAM (run 2026-12-10T2228Z)

Definitions only. Anthropic's frozen claims (`EndStatement`) give, for every `κ`, a program `P` of
`EndStatement.Instr` (cells named by integers, words `BitVec W`). Reader C's claims ask for a program of
`Reader3SC.Instr R` (registers, a read-only input tape, memory `ℕ → ℕ` addressed by words, an output tape).
`prog sh P` runs `P` on reader C's machine at the same word size `W = w`:

* memory: Anthropic's cell `a` (an integer in `[-2^(W-1), 2^(W-1))`) is reader C's cell `a mod 2^W`; every
  reachable Anthropic cell is in that range once the names written in `P` are (`NamesOK`);
* `setup`: `n` into cell 0, the tape's first `L = α n^e` cells into cells `1 … L` (and, for APSP, the weights
  of absent edges set to 0, as Anthropic's input writes them);
* `body`: one block of exactly 10 instructions per instruction of `P` (`cblock`), block `p` at `S + 10 p`;
  registers: r0 = 0 always, r1 address, r2–r4 temporaries;
* exits at `S + 10 |P|` (reject; also where a run past the end of `P` lands) and `S + 10 |P| + 3` (accept):
  a decision problem emits `[0]` or `[1]`; a problem with an output emits Anthropic's output cells
  `1 + L, …, 1 + L + M - 1` (`M = γ n^f`) after an accept.
-/

namespace A4C

open Reader3SC

abbrev R : ℕ := 10

/-- The shape of a problem: input length `α n^e`; output `none` (decision) or `some (γ, f)` (`γ n^f` cells);
`fix`: zero the second block of `n²` cells where the first block is 0 (APSP's weights of absent edges). -/
structure Shape where
  α : ℕ
  e : ℕ
  out : Option (ℕ × ℕ)
  fix : Bool

def Shape.L (sh : Shape) (n : ℕ) : ℕ := sh.α * n ^ sh.e

def Shape.M (sh : Shape) (n : ℕ) : ℕ :=
  match sh.out with
  | none => 0
  | some (γ, f) => γ * n ^ f

/-- Materialise the word address of Anthropic's cell named `i` in register `r` (2 instructions). -/
def addr (r : Fin R) (i : Int) : List (Instr R) :=
  [.const r i.natAbs, if i < 0 then .sub r 0 r else .add r 0 r]

/-- A no-op: r0 := 0 + 0. -/
def nop : Instr R := .add 0 0 0

/-- Pad a block to exactly 10 instructions. -/
def pad (l : List (Instr R)) : List (Instr R) := l ++ List.replicate (10 - l.length) nop

/-- Where Anthropic's program position `l` lives: its block, or the reject exit if `l ≥ |P|`. -/
def tgt (S np l : ℕ) : ℕ := if l < np then S + 10 * l else S + 10 * np

/-- The block of Anthropic's instruction at position `p` (`np = |P|`, `S` the start of the body). -/
def cblock (S np p : ℕ) : EndStatement.Instr → List (Instr R)
  | .one i => pad (addr 1 i ++ [.const 2 1, .store 1 2])
  | .add i j k => pad (addr 1 j ++ [.load 2 1] ++ addr 1 k ++ [.load 3 1, .add 4 2 3] ++ addr 1 i ++ [.store 1 4])
  | .sub i j k => pad (addr 1 j ++ [.load 2 1] ++ addr 1 k ++ [.load 3 1, .sub 4 2 3] ++ addr 1 i ++ [.store 1 4])
  | .mul i j k => pad (addr 1 j ++ [.load 2 1] ++ addr 1 k ++ [.load 3 1, .mul 4 2 3] ++ addr 1 i ++ [.store 1 4])
  | .load i j => pad (addr 1 j ++ [.load 2 1, .load 3 2] ++ addr 1 i ++ [.store 1 3])
  | .store i j => pad (addr 1 i ++ [.load 2 1] ++ addr 1 j ++ [.load 3 1, .store 2 3])
  | .bltz i l => pad (addr 1 i ++ [.load 2 1, .add 3 2 2, .lt 4 3 2, .jmpz 4 (S + 10 * (p + 1)), .jmp (tgt S np l)])
  | .accept => pad [.jmp (S + 10 * np + 3)]
  | .reject => pad [.jmp (S + 10 * np)]

/-- The body: the blocks of `P` in order. -/
def body (S : ℕ) (P : List EndStatement.Instr) : List (Instr R) :=
  (List.ofFn fun p : Fin P.length => cblock S P.length p (P.get p)).flatten

/-- The copy loop, starting at position `q`: for `i < L` (r6), cell `i + 1` := tape cell `i`. -/
def copyLoop (q : ℕ) : List (Instr R) :=
  [.lt 9 5 6, .jmpz 9 (q + 7), .input 2 5, .add 3 5 8, .store 3 2, .add 5 5 8, .jmp q]

/-- APSP's fix loop, starting at position `q`, with `n²` in r6: for `i < n²`, if cell `1 + i` is 0 then
cell `1 + n² + i` := 0. -/
def fixLoop (q : ℕ) : List (Instr R) :=
  [.lt 9 5 6, .jmpz 9 (q + 10), .add 3 5 8, .load 2 3, .add 3 3 6, .jmpz 2 (q + 7), .jmp (q + 8),
   .store 3 0, .add 5 5 8, .jmp q]

/-- Setup: r7 := n, r8 := 1, r6 := L, cell 0 := n, copy loop; then (if `fix`) r6 := n², r5 := 0, fix loop. -/
def setup (sh : Shape) : List (Instr R) :=
  let pre := [Instr.size 7, .const 8 1, .const 6 sh.α] ++ List.replicate sh.e (Instr.mul 6 6 7) ++
    [Instr.store 0 7, .const 5 0]
  let q := pre.length
  pre ++ copyLoop q ++
    (if sh.fix then [Instr.mul 6 7 7, .const 5 0] ++ fixLoop (q + 9) else [])

/-- Start of the body. -/
def S (sh : Shape) : ℕ := (setup sh).length

/-- The output loop at position `q`: r6 := L + 1 and r9 := M already; emit cells `L + 1 + i` for `i < M`. -/
def outLoop (q : ℕ) : List (Instr R) :=
  [.lt 4 5 9, .jmpz 4 (q + 7), .add 3 6 5, .load 2 3, .emit 2, .add 5 5 8, .jmp q, .halt]

/-- The exits, at `E = S + 10 |P|`: reject (3 instructions), then accept. -/
def exits (sh : Shape) (E : ℕ) : List (Instr R) :=
  match sh.out with
  | none => [.const 2 0, .emit 2, .halt, .const 2 1, .emit 2, .halt]
  | some (γ, f) =>
    let pre := [Instr.halt, .halt, .halt, .size 7, .const 8 1, .const 6 sh.α] ++
      List.replicate sh.e (Instr.mul 6 6 7) ++ [Instr.const 9 γ] ++ List.replicate f (Instr.mul 9 9 7) ++
      [Instr.add 6 6 8, .const 5 0]
    pre ++ outLoop (E + pre.length)

/-- The compiled program. -/
def prog (sh : Shape) (P : List EndStatement.Instr) : List (Instr R) :=
  setup sh ++ body (S sh) P ++ exits sh (S sh + 10 * P.length)

/-- The names (cells written in the program text) of an instruction. -/
def names : EndStatement.Instr → List Int
  | .one i => [i]
  | .add i j k => [i, j, k]
  | .sub i j k => [i, j, k]
  | .mul i j k => [i, j, k]
  | .load i j => [i, j]
  | .store i j => [i, j]
  | .bltz i _ => [i]
  | .accept => []
  | .reject => []

/-- Every name written in `P` is a signed `W`-bit word. -/
def NamesOK (W : ℕ) (P : List EndStatement.Instr) : Prop :=
  ∀ ins ∈ P, ∀ i ∈ names ins, -(2 : Int) ^ (W - 1) ≤ i ∧ i < (2 : Int) ^ (W - 1)

/-- The memory invariant: reader C's cell `u < 2^W` holds Anthropic's cell `toInt u`. -/
def Inv (W : ℕ) (m : Int → BitVec W) (mem : ℕ → ℕ) : Prop :=
  ∀ u < 2 ^ W, mem u = (m (BitVec.ofNat W u).toInt).toNat

/-- Partial runs of reader C's machine: `t` steps from `c` to `d` (no halting required). -/
inductive Reach {R : ℕ} (w n : ℕ) (P : List (Instr R)) (inp : ℕ → ℕ) : Config R → ℕ → Config R → Prop
  | refl (c : Config R) : Reach w n P inp c 0 c
  | step (c c' d : Config R) (t : ℕ) :
      stepCfg w n P inp c = some c' → Reach w n P inp c' t d → Reach w n P inp c (t + 1) d

/-- APSP's input as Anthropic writes it: the weight of an absent edge is 0. -/
def fixCells (sh : Shape) (n : ℕ) (cells : ℕ → ℤ) : ℕ → ℤ := fun i =>
  if sh.fix ∧ n * n ≤ i ∧ i < 2 * (n * n) ∧ cells (i - n * n) = 0 then 0 else cells i

/-- What the compiled program emits after Anthropic's run ends with verdict `v` and memory `m'`. -/
def expectedOut (sh : Shape) (W n : ℕ) (v : Bool) (m' : Int → BitVec W) : List ℕ :=
  match sh.out with
  | none => [if v then 1 else 0]
  | some _ => if v then List.ofFn fun a : Fin (sh.M n) => (m' ((1 + sh.L n + a.val : ℕ) : Int)).toNat else []

/-- A generous bound on the steps outside the body. -/
def overhead (sh : Shape) (n : ℕ) : ℕ :=
  20 * (sh.L n + sh.M n + (if sh.fix then n * n else 0)) + 40 * (sh.e + (sh.out.map Prod.snd).getD 0) + 100

end A4C
