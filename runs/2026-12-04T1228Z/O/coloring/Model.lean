import Mathlib

/-!
# A proper-colouring checker: the function (general tool for target O, O105 colouring readings)

Input word: `y.flatMap (fun b => [true, b]) ++ [false, false] ++ w` (O105 reader A's `pairEncode`), where `y` is
an adjacency matrix written row by row and `w` a colouring written one-hot (`c` bits per vertex). `chk c`
accepts iff `w` decodes into `m` colours `cs` and `y` has `m` rows of `m` bits in which every `1` at `(i, j)` has
`cs[i] ≠ cs[j]`. The stack machine computing it is `ColorCheck.computable` (`Machine.lean`); the facts that make
it a colouring checker for reader A's encodings are in `Sem.lean`.
-/

namespace ColorModel

variable (c : ℕ) [NeZero c]

/-- Split the pair code: `[true, b]` = one bit of `y`, `[false, _]` = end of `y`; anything else is malformed. -/
def spY : List Bool → Option (List Bool × List Bool)
  | true :: b :: r => (spY r).map fun p => (b :: p.1, p.2)
  | false :: _ :: r => some ([], r)
  | _ => none

/-- Decode a one-hot colouring, `c` bits per vertex: position `j` in the current block, the colour found so far. -/
def rdW : Fin c → Option (Fin c) → List Bool → Option (List (Fin c))
  | j, _, [] => if j.val = 0 then some [] else none
  | j, found, b :: w =>
    if b && found.isSome then none
    else
      if h : j.val + 1 = c then
        match (if b then some j else found) with
        | none => none
        | some k => (rdW 0 none w).map (k :: ·)
      else rdW ⟨j.val + 1, by have := j.isLt; omega⟩ (if b then some j else found) w

/-- One row: the colour `ci` of the row's vertex against the colours `cs` of all vertices, consuming one bit of
the matrix per vertex; `none` if a `1` joins two vertices of the same colour or the matrix runs out. -/
def rowOK (ci : Fin c) : List (Fin c) → List Bool → Option (List Bool)
  | [], y => some y
  | _ :: _, [] => none
  | cj :: cs, b :: y => if b && decide (ci = cj) then none else rowOK ci cs y

/-- All rows, one per remaining colour `ci :: rs`; at the end the matrix must be used up. -/
def allOK (cs : List (Fin c)) : List (Fin c) → List Bool → Bool
  | [], y => y.isEmpty
  | ci :: rs, y =>
    match rowOK c ci cs y with
    | none => false
    | some y' => allOK cs rs y'

/-- **The checker.** -/
def chk (u : List Bool) : Bool :=
  match spY u with
  | none => false
  | some (y, w) =>
    match rdW c 0 none w with
    | none => false
    | some cs => allOK c cs cs y

end ColorModel
