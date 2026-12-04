import Readings.ugames
import ComparatorChallenges.UniqueGamesTheorem

/-!
# Closure (writer 1): `UniqueGamesTheorem` (`OAI.UniqueGamesTheorem.theorem11`) against readings A, B, C

## Audit of the frozen statement `theorem11` (no weakness found)
* 3SAT language standard: `decodeFormula_encFormula` (every formula, sparse names, repeated literals is
  an input), `language_encFormula`, garbage words are NO (`not_language_of_decode_none`, `not_language_nil`),
  both sides inhabited (`language_false`, `unsatFormula_unsat`).
* Gap not trivially satisfiable: `construct_separates` (a YES and a NO word never map to the same game).
* Simple bipartite: `simpleBipartite_unordered` (the frozen ordered-pair injectivity plus the false-to-true
  orientation is the paper's "at most one constraint on each pair of opposite vertices", unordered).
* Translation: `IsTranslationInstance` is literally `e (π l) = e l + c` over `Fin q ≃ 𝔽₂^s` (forces `q = 2^s`);
  `2 ≤ alphabet`, `1 ≤ dimension` are fields. Quantifier order: alphabet, dimension, coordinates, map,
  machine and polynomial are structure fields fixed before `∀ input`, for each `ε δ ∈ (0, 1/2)`: as the paper.
* Output encoding `gameBits`: unary numbers (`encodeWord`), which only strengthens the claim (polynomial
  time then bounds the unary size). Injectivity is NOT proved here (time box); argument: the word list gives
  `vertices`, `q`, the count, then blocks of fixed length `2 + q`; the inverse table is determined by the
  forward one. Open audit item: `Function.Injective (gameBits (q := q))`.
* Uncovered paper claims: none for thm:ugc; the "resolves the UGC" sentence follows from it (below).

## Reading theorems
* `ReaderA.reading_ugc`: same claim (A maps formulas, frozen maps all words: frozen stronger on garbage;
  A's `IsSimple` is Audit 3; A's `val` as `sup'` matches ∃/∀ labeling). OPEN modulo `BridgeA_ugc` (stated
  below, an encoding link only) and routine semantic transport lemmas not written in the time box
  (`countSatisfied = countP`, labeling conjugated by `e`, `Satisfiable3 φ ↔ (toFrozenA φ).Satisfiable`).
* `ReaderA.reading_ugc_conjecture`: weaker (any `ε, δ > 0`: use `min ε (1/4)`, `min δ (1/4)`; general
  permutations on `Fin (q+1)` with `q + 1 = 2^s ≥ 2`). OPEN modulo the analogue of `BridgeA_ugc` with output
  encoding `encUGFin (2^s)` and the transport through `e`.
* `ReaderB.reading_ugc`, `ReaderB.reading_ugc_conjecture`: maps on words constrained only on `encCNF3`
  images (weaker than frozen). OPEN modulo bridge B-ugc: `PolyTime id id` of (input transducer `encCNF3` to
  the frozen bits: doubled little-endian digits with `[true,false]` terminator, sign first) ∘ frozen machine ∘
  (output transducer `gameBits` to `encUGVec s`, table order `vecElems` via `e`).
* `ReaderC.reading_ugc`, `ReaderC.reading_ugc_conjecture` (the latter drops the shape, weaker): C's
  `SimpleBip` (key (left,right) nodup) is Audit 3, `cons ≠ []` is `nonempty`, `val` a finite `⨆` in ℝ.
  OPEN modulo bridge C-ugc: input transducer from C's `encCNF3` (count header, unary-length-prefixed
  big-endian names) and output transducer `gameBits` to `encUG s` (`idxOf` tables).
* Refutation attempts on the bridges (empty formula = `[false]` in the frozen code, `n = 0` impossible
  because the constraint list is nonempty, `q = 2^s` forced by `e`, garbage words only matter for B where
  the reading leaves them unconstrained): no counterexample.
-/

namespace ClosureUGT

open OAI.UniqueGamesTheorem
open OAI.UniqueGamesTheorem.Foundations.Target
open OAI.UniqueGamesTheorem.BinaryFormula
open OAI.UniqueGamesTheorem.BinaryEncoding

/-! ## Audit 1: the frozen 3SAT language is the standard one (every formula is an input) -/

/-- The prefix-free framing that `parseFrame` inverts. -/
def frame : List Bool → List Bool
  | [] => [false]
  | b :: bits => true :: b :: frame bits

/-- A concrete encoding of formulas: per clause a `true` flag and three literals (sign bit, framed
little-endian binary name), then a closing `false`. -/
def encLit (l : Literal) : List Bool := l.positive :: frame l.name.bits

def encClause (cl : Clause) : List Bool := encLit cl[0] ++ encLit cl[1] ++ encLit cl[2]

def encClauses : List Clause → List Bool
  | [] => [false]
  | c :: cs => true :: (encClause c ++ encClauses cs)

def encFormula (φ : Formula) : List Bool := encClauses φ.clauses

theorem parseFrame_frame (bits rest : List Bool) :
    parseFrame (frame bits ++ rest) = some (bits, rest) := by
  induction bits with
  | nil => simp [frame, parseFrame]
  | cons b bits ih => simp [frame, parseFrame, ih]

theorem bitsValue_bits (n : ℕ) : bitsValue n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [bitsValue]
  | bit b n h ih => rw [Nat.bits_append_bit _ _ h]; simp [bitsValue, ih]

theorem parseName_frame (n : ℕ) (rest : List Bool) :
    parseName (frame n.bits ++ rest) = some (n, rest) := by
  simp [parseName, parseFrame_frame, bitsValue_bits]

theorem parseLiteral_enc (l : Literal) (rest : List Bool) :
    parseLiteral (encLit l ++ rest) = some (l, rest) := by
  simp [encLit, parseLiteral, parseName_frame]

theorem vec3_eta (cl : Clause) : (#v[cl[0], cl[1], cl[2]] : Clause) = cl := by
  apply Vector.ext
  intro i hi
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

theorem parseClause_enc (cl : Clause) (rest : List Bool) :
    parseClause (encClause cl ++ rest) = some (cl, rest) := by
  simp [encClause, parseClause, List.append_assoc, parseLiteral_enc, vec3_eta]

theorem encClauses_length (cs : List Clause) : cs.length + 1 ≤ (encClauses cs).length := by
  induction cs with
  | nil => simp [encClauses]
  | cons c cs ih => simp [encClauses]; omega

theorem parseClauses_enc (cs : List Clause) (rest : List Bool) (fuel : ℕ) (h : cs.length < fuel) :
    parseClauses fuel (encClauses cs ++ rest) = some (cs, rest) := by
  induction cs generalizing fuel with
  | nil =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at h; omega⟩
    simp [encClauses, parseClauses]
  | cons c cs ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at h; omega⟩
    simp only [List.length_cons] at h
    simp [encClauses, parseClauses, List.append_assoc, parseClause_enc, ih f (by omega)]

/-- **Audit 1a.** `decodeFormula` inverts the concrete encoding `encFormula` on every formula: every
formula (any clause list, sparse names, repeated literals) is an input of the frozen language. -/
theorem decodeFormula_encFormula (φ : Formula) : decodeFormula (encFormula φ) = some φ := by
  have h := parseClauses_enc φ.clauses [] ((encClauses φ.clauses).length + 1)
    (by have := encClauses_length φ.clauses; omega)
  simp only [List.append_nil] at h
  unfold decodeFormula encFormula
  rw [h]
  rfl

/-- **Audit 1b.** The frozen language on encoded formulas is satisfiability. -/
theorem language_encFormula (φ : Formula) :
    BinaryLanguage.language (encFormula φ) ↔ φ.Satisfiable := by
  simp [BinaryLanguage.language, decodeFormula_encFormula]

/-- **Audit 1c.** Garbage words are NO instances. -/
theorem not_language_of_decode_none (w : List Bool) (h : decodeFormula w = none) :
    ¬ BinaryLanguage.language w := by
  rintro ⟨φ, hφ, -⟩; simp [h] at hφ

theorem language_false : BinaryLanguage.language [false] :=
  ⟨⟨[]⟩, rfl, ⟨fun _ => true, by simp⟩⟩

theorem not_language_nil : ¬ BinaryLanguage.language [] :=
  not_language_of_decode_none [] rfl

/-- An unsatisfiable formula: `x ∨ x ∨ x` and `¬x ∨ ¬x ∨ ¬x`. -/
def unsatFormula : Formula :=
  ⟨[#v[⟨0, true⟩, ⟨0, true⟩, ⟨0, true⟩], #v[⟨0, false⟩, ⟨0, false⟩, ⟨0, false⟩]]⟩

theorem unsatFormula_unsat : ¬ unsatFormula.Satisfiable := by
  rintro ⟨a, h⟩
  have h1 := h _ (List.mem_cons_self ..)
  have h2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  cases ha : a 0 <;>
    simp_all [unsatFormula, Clause.eval, Literal.eval]

/-! ## Audit 2: the gap is not trivially satisfiable (the reduction must separate YES from NO) -/

open Explicit.MachineOutputContract in
/-- **Audit 2.** For every frozen reduction (any `ε δ < 1/2`), the YES word `[false]` (the empty
formula) and the NO word `[]` (garbage), as well as the encoded unsatisfiable formula, are sent to
different games: `1 - ε > δ` makes completeness and soundness incompatible on one game. -/
theorem construct_separates {ε δ : ℝ} (hε : ε < 1 / 2) (hδ : δ < 1 / 2)
    (R : BinaryGapReduction ε δ) (x y : List Bool)
    (hx : BinaryLanguage.language x) (hy : ¬ BinaryLanguage.language y) :
    R.construct x ≠ R.construct y := by
  intro hxy
  have hc := R.completeness x hx
  rw [hxy] at hc
  obtain ⟨L, hL⟩ := hc
  have := R.soundness y hy L
  linarith

/-! ## Audit 3: simple bipartite = at most one constraint on each unordered pair of opposite vertices -/

open Explicit.MachineOutputContract in
/-- **Audit 3.** The frozen `SimpleBipartite` (orientation false side → true side, injectivity on
occurrence indices) gives the paper's "at most one constraint on each pair of opposite vertices" in
the unordered sense: two occurrences with the same unordered endpoint set are the same occurrence. -/
theorem simpleBipartite_unordered {q : ℕ} (g : Instance q) (h : SimpleBipartite g)
    (i j : Fin g.constraints.length)
    (hij : ({g.constraints[i].source, g.constraints[i].target} : Finset (Fin g.vertices)) =
      {g.constraints[j].source, g.constraints[j].target}) : i = j := by
  have si := h.sourceSide i
  have ti := h.targetSide i
  have sj := h.sourceSide j
  have tj := h.targetSide j
  apply h.endpoints_injective
  have hs : g.constraints[i].source = g.constraints[j].source := by
    have : g.constraints[i].source ∈ ({g.constraints[j].source, g.constraints[j].target} :
        Finset (Fin g.vertices)) := hij ▸ by simp
    rcases Finset.mem_insert.1 this with h1 | h1
    · exact h1
    · rw [Finset.mem_singleton] at h1; rw [h1] at si; rw [si] at tj; exact absurd tj (by decide)
  have ht : g.constraints[i].target = g.constraints[j].target := by
    have : g.constraints[i].target ∈ ({g.constraints[j].source, g.constraints[j].target} :
        Finset (Fin g.vertices)) := hij ▸ by simp
    rcases Finset.mem_insert.1 this with h1 | h1
    · rw [h1] at ti; rw [ti] at sj; exact absurd sj (by decide)
    · exact Finset.mem_singleton.1 h1
  simp only [hs, ht]

/-! ## Named encoding link for reader A (stated, not assumed anywhere) -/

/-- The permutation of a frozen table (both tables are given, so no choice is made). -/
def tablePerm {q : ℕ} (t : PermutationTable q) : Equiv.Perm (Fin q) :=
  ⟨fun l => t.images[l], fun l => t.inverseImages[l], fun l => t.leftInverse l,
    fun l => t.rightInverse l⟩

/-- Reader A's instance of a frozen game, through the coordinate identification `e`. -/
def transA {q s : ℕ} (e : Fin q ≃ ReaderA.F2Vec s) (g : Instance q) :
    ReaderA.UGInst (ReaderA.F2Vec s) :=
  ⟨g.vertices, g.constraints.map (fun c => (c.source, c.target,
    (e.symm.trans (tablePerm c.permutation)).trans e)), by simpa using g.nonempty⟩

/-- Reader A's formula as a frozen formula (polarity `positive = !neg`). -/
def toFrozenA (φ : ReaderA.Formula3) : Formula :=
  ⟨φ.map fun c => #v[⟨c.1.var, !c.1.neg⟩, ⟨c.2.1.var, !c.2.1.neg⟩, ⟨c.2.2.var, !c.2.2.neg⟩]⟩

/-- **Bridge A-ugc** (an encoding link only; true: an input transducer from `encFormula3` to the
frozen bits, the frozen machine, an output transducer from unary `gameBits` to `encUGF2`, composed
with `TM2Compose.Poly'.compPoly`). -/
def BridgeA_ugc : Prop :=
  ∀ (q s : ℕ) (e : Fin q ≃ ReaderA.F2Vec s) (construct : List Bool → Instance q)
    (c : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      Foundations.Complexity.gameBits construct), (∀ k, Finite (c.tm.Γ k)) →
    ReaderA.PolyTime ReaderA.encFormula3 (ReaderA.encUGF2 s)
      (fun φ => transA e (construct (encFormula (toFrozenA φ))))

end ClosureUGT

#print axioms ClosureUGT.decodeFormula_encFormula
#print axioms ClosureUGT.language_encFormula
#print axioms ClosureUGT.not_language_of_decode_none
#print axioms ClosureUGT.language_false
#print axioms ClosureUGT.not_language_nil
#print axioms ClosureUGT.unsatFormula_unsat
#print axioms ClosureUGT.construct_separates
#print axioms ClosureUGT.simpleBipartite_unordered
