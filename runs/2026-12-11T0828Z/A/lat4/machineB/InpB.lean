import Machine4.BDefs
import Machine4.InputXdB

/-!
# Writer IB, part 1: the translating stack machine `R` (run 2026-12-11T0828Z)

`R` reads `bEnc w` (three bits per symbol of reader B) on stack `inp`, with
`w = encGap [n, k, m, p, q] [a2, d0] B`, and leaves Anthropic's string of `((n,q,k,m,p,a2), B, d0)` on `out`.

* decoding: the bits are decoded block by block onto `W` (reversed), then moved back onto `inp` (in order);
* a natural number (reader B: binary, most significant bit first, then `sep`) is parsed into the code
  `pre ++ natC bits` of Anthropic, *in order* (first letter on top), on its own stack (`tgt c`); leading zeros are
  dropped (so `0`, written `[zero]`, gives `natC []`);
* the header `n, k, m, p, q` lands on `Hn, Hk, Hm, Hp, Hq` and is flushed onto `O` (the output so far, reversed:
  top = last letter) in Anthropic's order `n, q, k, m, p`; a rational is parsed into `F` (sign and numerator) and
  `G` (denominator), then flushed; `d0` is kept on `Dn`, `Dd` until the end;
* the bits of `n` (on `NB` while parsing `n`) are reversed onto `NB2`, converted to unary on `U`;
* the matrix: rows until the input is empty; a row is `n` entries (counted with `U`/`U2`), with the row and column
  indices as binary counters `CI`, `CJ` (lowest bit on top);
* `O` is then completed with `d0` and poured onto `out`.
-/

noncomputable section

namespace Machine4
namespace InpB

open Spec InXd

inductive Sym
  | b (x : Bool)
  | z
  | o
  | sp
  | ng
  | t
  deriving DecidableEq, Fintype

inductive Stk
  | inp | out | W | O | Hn | Hk | Hm | Hp | Hq | F | G | Dn | Dd | NB | NB2 | U | U2 | T | CI | CJ
  | clk | P | A | B | B2
  deriving DecidableEq

instance : Fintype Stk :=
  ⟨{.inp, .out, .W, .O, .Hn, .Hk, .Hm, .Hp, .Hq, .F, .G, .Dn, .Dd, .NB, .NB2, .U, .U2, .T, .CI, .CJ, .clk, .P, .A,
    .B, .B2}, by intro x; cases x <;> simp⟩

/-- Contexts of a rational: `a2`, `d0`, a matrix entry. -/
inductive RC
  | ra | rd | re
  deriving DecidableEq

instance : Fintype RC := ⟨{.ra, .rd, .re}, by intro x; cases x <;> simp⟩

/-- Contexts of a natural number. -/
inductive NC
  | nN | nK | nM | nP | nQ
  | num (r : RC) (s : Bool)
  | den (r : RC)
  deriving DecidableEq, Fintype

/-- Flush jobs (a stack poured onto `O`). -/
inductive FJ
  | hN | hQ | hK | hM | hP | aF | aG | eF | eG | dF | dG
  deriving DecidableEq

instance : Fintype FJ := ⟨{.hN, .hQ, .hK, .hM, .hP, .aF, .aG, .eF, .eG, .dF, .dG}, by intro x; cases x <;> simp⟩

inductive St
  | dA | dB (x : Bool) | dC (x y : Bool) | mv
  | nb (c : NC) | z0 (c : NC) | z1 (c : NC)
  | ri (r : RC)
  | fl (j : FJ)
  | rv | cv | dbl | bk
  | row | wr (w : Bool) | rs (w : Bool) | ent | rst | clrJ | inc (w : Bool) | inc2 (w : Bool)
  | oOut
  deriving DecidableEq, Fintype

abbrev bs (l : List Bool) : List Sym := l.map Sym.b

/-- Reader B's symbols. -/
def sOf : ReaderLat4B.Sym → Sym
  | .zero => .z
  | .one => .o
  | .sep => .sp
  | .neg => .ng
  | .blank => .z

/-- Decoding of a block of three bits. -/
def d3 (x y z : Bool) : Sym := sOf (dec3 x y z)

def tgt : NC → Stk
  | .nN => .Hn
  | .nK => .Hk
  | .nM => .Hm
  | .nP => .Hp
  | .nQ => .Hq
  | .num .rd _ => .Dn
  | .num _ _ => .F
  | .den .rd => .Dd
  | .den _ => .G

/-- Pushed on top of the code of a number (the letters before it in Anthropic's string). -/
def pre : NC → List Sym
  | .nN => bs [true, true]
  | .nK | .nM | .nP | .nQ => bs [true]
  | .num _ s => bs (true :: true :: bitC s)
  | .den _ => []

def flNext : FJ → St
  | .hN => .fl .hQ
  | .hQ => .fl .hK
  | .hK => .fl .hM
  | .hM => .fl .hP
  | .hP => .ri .ra
  | .aF => .fl .aG
  | .aG => .ri .rd
  | .eF => .fl .eG
  | .eG => .inc true
  | .dF => .fl .dG
  | .dG => .oOut

def src : FJ → Stk
  | .hN => .Hn
  | .hQ => .Hq
  | .hK => .Hk
  | .hM => .Hm
  | .hP => .Hp
  | .aF => .F
  | .aG => .G
  | .eF => .F
  | .eG => .G
  | .dF => .Dn
  | .dG => .Dd

def natNext : NC → St
  | .nN => .nb .nK
  | .nK => .nb .nM
  | .nM => .nb .nP
  | .nP => .nb .nQ
  | .nQ => .fl .hN
  | .num r _ => .nb (.den r)
  | .den .ra => .fl .aF
  | .den .re => .fl .eF
  | .den .rd => .rv

def nbP (c : NC) (x : Bool) : List Sym := if c = .nN then [.b x] else []

/-- The code of a bit, as pushed (first letter on top). -/
def blk (x : Bool) : List Sym := bs (true :: bitC x)

def cnt : Bool → Stk
  | true => .CJ
  | false => .CI

/-- Pushed on `O` for a bit of a counter (its letters reversed). -/
def fW : Sym → List Sym
  | .b x => (blk x).reverse
  | _ => []

def rdR : St → Option Stk
  | .dA | .dB _ | .dC _ _ => some .inp
  | .mv => some .W
  | .nb _ => none
  | .z0 _ | .z1 _ | .ri _ => some .inp
  | .fl j => some (src j)
  | .rv => some .NB
  | .cv => some .NB2
  | .dbl => some .U
  | .bk => some .U2
  | .row => some .inp
  | .wr w => some (cnt w)
  | .rs _ => some .T
  | .ent => some .U
  | .rst => some .U2
  | .clrJ => some .CJ
  | .inc w => some (cnt w)
  | .inc2 _ => some .T
  | .oOut => some .O

def δR : St → Option Sym → Option (St × (Stk → List Sym))
  | .dA, some (.b x) => some (.dB x, pp [])
  | .dA, none => some (.mv, pp [])
  | .dB x, some (.b y) => some (.dC x y, pp [])
  | .dC x y, some (.b z) => some (.dA, pp [(.W, [d3 x y z])])
  | .mv, some s => some (.mv, pp [(.inp, [s])])
  | .mv, none => some (.nb .nN, pp [])
  | .nb c, _ => some (.z0 c, pp [(tgt c, [.b false])])
  | .z0 c, some .z => some (.z0 c, pp [])
  | .z0 c, some .o => some (.z1 c, pp [(tgt c, blk true), (.NB, nbP c true)])
  | .z0 c, some .sp => some (natNext c, pp [(tgt c, pre c)])
  | .z1 c, some .z => some (.z1 c, pp [(tgt c, blk false), (.NB, nbP c false)])
  | .z1 c, some .o => some (.z1 c, pp [(tgt c, blk true), (.NB, nbP c true)])
  | .z1 c, some .sp => some (natNext c, pp [(tgt c, pre c)])
  | .ri r, some .ng => some (.nb (.num r true), pp [])
  | .ri r, some .z => some (.nb (.num r false), pp [(.inp, [.z])])
  | .ri r, some .o => some (.nb (.num r false), pp [(.inp, [.o])])
  | .fl j, some x => some (.fl j, pp [(.O, [x])])
  | .fl j, none => some (flNext j, pp [])
  | .rv, some x => some (.rv, pp [(.NB2, [x])])
  | .rv, none => some (.cv, pp [])
  | .cv, some (.b x) => some (.dbl, pp [(.U2, if x then [.t] else [])])
  | .cv, none => some (.row, pp [(.O, [.b true])])
  | .dbl, some .t => some (.dbl, pp [(.U2, [.t, .t])])
  | .dbl, none => some (.bk, pp [])
  | .bk, some .t => some (.bk, pp [(.U, [.t])])
  | .bk, none => some (.cv, pp [])
  | .row, some x => some (.wr false, pp [(.inp, [x]), (.O, [.b true, .b true])])
  | .row, none => some (.fl .dF, pp [(.O, [.b false])])
  | .wr w, some x => some (.wr w, pp [(.O, fW x), (.T, [x])])
  | .wr w, none => some (.rs w, pp [(.O, [.b false])])
  | .rs w, some x => some (.rs w, pp [(cnt w, [x])])
  | .rs false, none => some (.ent, pp [])
  | .rs true, none => some (.ri .re, pp [])
  | .ent, some .t => some (.wr true, pp [(.U2, [.t]), (.O, [.b true, .b true])])
  | .ent, none => some (.rst, pp [(.O, [.b false])])
  | .rst, some x => some (.rst, pp [(.U, [x])])
  | .rst, none => some (.clrJ, pp [])
  | .clrJ, some _ => some (.clrJ, pp [])
  | .clrJ, none => some (.inc false, pp [])
  | .inc w, some (.b true) => some (.inc w, pp [(.T, [.b false])])
  | .inc w, some (.b false) => some (.inc2 w, pp [(cnt w, [.b true])])
  | .inc w, none => some (.inc2 w, pp [(cnt w, [.b true])])
  | .inc2 w, some x => some (.inc2 w, pp [(cnt w, [x])])
  | .inc2 true, none => some (.ent, pp [])
  | .inc2 false, none => some (.row, pp [])
  | .oOut, some (.b x) => some (.oOut, pp [(.out, [.b x])])
  | _, _ => none

/-- The translator (without its clock). -/
def R : Spec Stk St Sym := ⟨rdR, δR⟩

/-! ## Tests -/

example : R.δ (.z1 (.num .re true)) (some .sp) = some (.nb (.den .re), pp [(.F, bs [true, true, true, false, false])]) :=
  rfl
example (w : Bool) : R.δ (.inc w) (some (.b true)) = some (.inc w, pp [(.T, [.b false])]) := rfl
example (c : NC) : R.δ (.z0 c) (some .sp) = some (natNext c, pp [(tgt c, pre c)]) := rfl
example (j : FJ) (x : Sym) : R.δ (.fl j) (some x) = some (.fl j, pp [(.O, [x])]) := rfl
example (j : FJ) : R.δ (.fl j) none = some (flNext j, pp []) := rfl

end InpB
end Machine4
