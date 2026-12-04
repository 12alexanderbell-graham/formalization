import Closure.UnaryClauses
import Closure.TM2Compose
import Closure.TM2Transducer
import OAI.Computability.BinPacking.CookLevin.Completeness
import ComparatorChallenges.UniqueGamesTheorem
import ComparatorChallenges.IndependentSets

/-!
# Cook–Levin to two frozen 3SAT statements of OpenAI's release (target O: O105, O155)

**What is new.** OpenAI's own library (family BinPacking, scope document of the bin-packing family) proves
Cook–Levin: `OAI.BinPackingGames.Foundations.Complexity.CookLevin.Completeness.threeSATReduction` turns every
language with a polynomial-time TM2 verifier (`CookLevin.InNP`: `NPVerifier`, finite alphabets, witnesses of
polynomial length) into a polynomial-time reduction to satisfiability of 3-CNF formulas, written in a **unary**
code (`Complexity.formulaBits`). Runs 2026-12-04T0428Z and 0628Z looked for Cook–Levin in the k-median and
Unique Games libraries only and recorded it as absent from the release.

The frozen 3SAT statements of the Unique Games family (O155: `OAI.UniqueGamesTheorem.BinaryLanguage.language`,
sparse framed-binary names, every word an input) and of the independent-sets family (O105:
`OAI.LargeIndependentSets.formulaBits`, framed-binary count headers) use **binary** codes. `UnaryClauses`
rewrites the unary code into either one in polynomial time. Composed (`TM2Compose.Poly'.compPoly`):

* `cookLevin_ugt`: every `CookLevin.InNP` language reduces in polynomial time (a `FinTM2` with finite
  alphabets, identity encodings) to the frozen Unique Games 3SAT language;
* `cookLevin_is`: every `CookLevin.InNP` language reduces in polynomial time to satisfiability of the frozen
  independent-sets formulas, computed in the frozen code `formulaBits`.

What these do not yet give: the readers' own `P`, `NP` and 3SAT encodings (a reader's `InNP` must first be
shown to be OpenAI's `CookLevin.InNP`: a pair-code translator per reader).
-/

open OAI
open OAI.BinPackingGames.Foundations
open UnaryClauses StackMachines

set_option linter.unusedSimpArgs false

namespace CookLevinFrozen

/-! ## OpenAI's unary formula code as `UnaryClauses` input -/

/-- A clause of OpenAI's dense formulas as three (index, sign) pairs. -/
def tup {n : ℕ} (cl : OAI.BinPackingGames.Foundations.Target.Clause n) : Fin 3 → ℕ × Bool :=
  fun i => (cl[i].variableIndex.val, cl[i].positive)

theorem encodeWords_flatMap {α : Type} (f : α → List ℕ) : ∀ l : List α,
    Complexity.encodeWords (l.flatMap f) = l.flatMap (fun a => Complexity.encodeWords (f a))
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, Complexity.encodeWords_append, encodeWords_flatMap f l, List.flatMap_cons]

theorem encodeWord_uw (n : ℕ) : Complexity.encodeWord n = uw n := rfl

theorem clause_bits {n : ℕ} (cl : OAI.BinPackingGames.Foundations.Target.Clause n) :
    Complexity.encodeWords (Complexity.clauseWords cl) = clU (tup cl) := by
  simp only [Complexity.clauseWords, Complexity.literalWords, Complexity.encodeWords_append]
  simp only [Complexity.encodeWords, encodeWord_uw, clU, litU, tup, List.append_assoc, List.append_nil]
  rfl

/-- OpenAI's unary code of a formula, as read by `UnaryClauses.fn_formula`. -/
theorem bp_bits (φ : OAI.BinPackingGames.Foundations.Target.Formula) :
    Complexity.formulaBits φ =
      uw φ.variables ++ uw (φ.clauses.map tup).length ++ (φ.clauses.map tup).flatMap clU := by
  simp only [Complexity.formulaBits, Complexity.formulaWords, Complexity.encodeWords_append,
    encodeWords_flatMap, clause_bits, List.length_map, List.flatMap_map]
  simp [Complexity.encodeWords, encodeWord_uw, List.append_assoc]

/-- The stack machine `UnaryClauses.computable P` has Boolean stacks. -/
theorem sm_finite (P : Par) : ∀ k, Finite ((UnaryClauses.computable P).tm.Γ k) := fun _ => by
  change Finite Bool; infer_instance

/-- Composition keeps every stack alphabet finite. -/
theorem compPoly_finite {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (hf : Turing.TM2ComputableInPolyTime ea eb f)
    (hg : Turing.TM2ComputableInPolyTime eb ec g) (h1 : ∀ k, Finite (hf.tm.Γ k))
    (h2 : ∀ k, Finite (hg.tm.Γ k)) : ∀ k, Finite ((TM2Compose.Poly'.compPoly hf hg).tm.Γ k) := by
  intro k
  rcases k with k | k | k
  · exact h1 k
  · exact h2 k
  · exact h2 _

/-! ## The Unique Games family's frozen 3SAT (O155) -/

namespace UG

open OAI.UniqueGamesTheorem.BinaryFormula OAI.UniqueGamesTheorem.BinaryEncoding

/-- Output code: one `true` before each clause, a `false` at the end, no header. -/
def P : Par := ⟨false, [true], [false]⟩

/-- OpenAI's dense formula as a frozen sparse formula (index `i` becomes name `i`). -/
def toUG (φ : OAI.BinPackingGames.Foundations.Target.Formula) : Formula :=
  ⟨φ.clauses.map fun cl => #v[⟨cl[0].variableIndex.val, cl[0].positive⟩,
    ⟨cl[1].variableIndex.val, cl[1].positive⟩, ⟨cl[2].variableIndex.val, cl[2].positive⟩]⟩

/-- The concrete code the frozen `decodeFormula` inverts (as in run 0628Z's closure). -/
def encLit (l : Literal) : List Bool := l.positive :: frameL l.name.bits

def encClause (cl : Clause) : List Bool := encLit cl[0] ++ encLit cl[1] ++ encLit cl[2]

def encClauses : List Clause → List Bool
  | [] => [false]
  | cl :: cs => true :: (encClause cl ++ encClauses cs)

theorem parseFrame_frame (bits rest : List Bool) :
    parseFrame (frameL bits ++ rest) = some (bits, rest) := by
  induction bits with
  | nil => simp [frameL, parseFrame]
  | cons b bits ih => simp [frameL, parseFrame, ih]

theorem bitsValue_bits (n : ℕ) : bitsValue n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [bitsValue]
  | bit b n h ih => rw [Nat.bits_append_bit _ _ h]; simp [bitsValue, ih]

theorem parseName_frame (n : ℕ) (rest : List Bool) :
    parseName (frameL n.bits ++ rest) = some (n, rest) := by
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
  | cons cl cs ih => simp [encClauses]; omega

theorem parseClauses_enc (cs : List Clause) (rest : List Bool) (fuel : ℕ) (h : cs.length < fuel) :
    parseClauses fuel (encClauses cs ++ rest) = some (cs, rest) := by
  induction cs generalizing fuel with
  | nil =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at h; omega⟩
    simp [encClauses, parseClauses]
  | cons cl cs ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at h; omega⟩
    simp only [List.length_cons] at h
    simp [encClauses, parseClauses, List.append_assoc, parseClause_enc, ih f (by omega)]

theorem decodeFormula_enc (ψ : Formula) : decodeFormula (encClauses ψ.clauses) = some ψ := by
  have h := parseClauses_enc ψ.clauses [] ((encClauses ψ.clauses).length + 1)
    (by have := encClauses_length ψ.clauses; omega)
  simp only [List.append_nil] at h
  unfold decodeFormula
  rw [h]
  rfl

theorem encClauses_map {n : ℕ} (cs : List (OAI.BinPackingGames.Foundations.Target.Clause n)) :
    encClauses (cs.map fun cl => #v[⟨cl[0].variableIndex.val, cl[0].positive⟩,
      ⟨cl[1].variableIndex.val, cl[1].positive⟩, ⟨cl[2].variableIndex.val, cl[2].positive⟩]) =
      (cs.map tup).flatMap (clB P) ++ P.endm := by
  induction cs with
  | nil => rfl
  | cons cl cs ih =>
    simp only [List.map_cons, encClauses, ih, List.flatMap_cons]
    simp [encClause, encLit, clB, litB, tup, P, List.append_assoc]

/-- **The translator on OpenAI's unary code**: it outputs the frozen code of `toUG φ`. -/
theorem fn_bp (φ : OAI.BinPackingGames.Foundations.Target.Formula) : fn P (Complexity.formulaBits φ) = encClauses (toUG φ).clauses := by
  rw [bp_bits, fn_formula]
  simp [P, toUG, encClauses_map]

theorem sat_iff (φ : OAI.BinPackingGames.Foundations.Target.Formula) : (toUG φ).Satisfiable ↔ φ.Satisfiable := by
  have key : ∀ (b p : Bool), ((if p then b else !b) = true) ↔ b = p := by
    intro b p; cases b <;> cases p <;> simp
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun i => a i.val, fun cl hcl => ?_⟩
    have := ha _ (List.mem_map.2 ⟨cl, hcl, rfl⟩)
    simp only [Clause.eval, Literal.eval, Bool.or_eq_true, key] at this
    simp only [OAI.BinPackingGames.Foundations.Target.Clause.eval, OAI.BinPackingGames.Foundations.Target.Literal.eval, Bool.or_eq_true, key]
    simpa using this
  · rintro ⟨a, ha⟩
    refine ⟨fun i => if h : i < φ.variables then a ⟨i, h⟩ else false, fun C hC => ?_⟩
    obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hC
    have := ha cl hcl
    simp only [OAI.BinPackingGames.Foundations.Target.Clause.eval, OAI.BinPackingGames.Foundations.Target.Literal.eval, Bool.or_eq_true, key] at this
    simp only [Clause.eval, Literal.eval, Bool.or_eq_true, key]
    simpa using this

/-- The translator as a polynomial-time computation from OpenAI's unary code. -/
noncomputable def translator : Turing.TM2ComputableInPolyTime Complexity.formulaBits
    (id : List Bool → List Bool) (fun φ => encClauses (toUG φ).clauses) :=
  TM2Transducer.ofWord (UnaryClauses.computable P) fn_bp

end UG

/-- **Cook–Levin to the frozen Unique Games 3SAT language (O155).** Every language with a polynomial-time
verifier in OpenAI's sense reduces, by a polynomial-time `FinTM2` with finite stack alphabets on raw bits, to
`OAI.UniqueGamesTheorem.BinaryLanguage.language`, the 3SAT language of the frozen `theorem11`. -/
theorem cookLevin_ugt (L : List Bool → Prop) (hL : Complexity.CookLevin.InNP L) :
    ∃ (r : List Bool → List Bool)
      (cl : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) r),
      (∀ k, Finite (cl.tm.Γ k)) ∧ ∀ x, L x ↔ OAI.UniqueGamesTheorem.BinaryLanguage.language (r x) := by
  obtain ⟨src, hfin⟩ := Complexity.CookLevin.Completeness.threeSATReduction L hL
  refine ⟨_, TM2Compose.Poly'.compPoly src.computation UG.translator,
    compPoly_finite _ _ hfin (sm_finite UG.P), fun x => ?_⟩
  rw [src.correct x, ← UG.sat_iff]
  simp only [Function.comp, OAI.UniqueGamesTheorem.BinaryLanguage.language, UG.decodeFormula_enc]
  constructor
  · intro h; exact ⟨_, rfl, h⟩
  · rintro ⟨ψ, hψ, h⟩; cases hψ; exact h

/-! ## The independent-sets family's frozen 3SAT (O105) -/

namespace IS

open OAI.LargeIndependentSets

/-- Output code: the framed clause count first, the framed length 3 before each clause, no end mark. -/
def P : Par := ⟨true, frameL [true, true], []⟩

def lit {n : ℕ} (l : OAI.BinPackingGames.Foundations.Target.Literal n) : Literal := ⟨l.variableIndex.val, l.positive⟩

/-- OpenAI's dense formula as a frozen independent-sets formula (three literals per clause). -/
def toIS (φ : OAI.BinPackingGames.Foundations.Target.Formula) : Formula :=
  ⟨φ.clauses.map fun cl => [lit cl[0], lit cl[1], lit cl[2]], by
    intro C hC
    obtain ⟨cl, -, rfl⟩ := List.mem_map.1 hC
    simp⟩

theorem frame_eq : ∀ x : List Bool, frame x = frameL x
  | [] => rfl
  | b :: x => by simp [frame, frameL, frame_eq x]

theorem bits_three : Nat.bits 3 = [true, true] := by
  rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, Nat.bit1_bits, show (1 : ℕ) = 2 * 0 + 1 by rfl, Nat.bit1_bits]
  rfl

theorem clauses_map {n : ℕ} (cs : List (OAI.BinPackingGames.Foundations.Target.Clause n)) :
    (cs.map fun cl => [lit cl[0], lit cl[1], lit cl[2]]).flatMap clauseBits = (cs.map tup).flatMap (clB P) := by
  induction cs with
  | nil => rfl
  | cons cl cs ih =>
    simp only [List.map_cons, List.flatMap_cons, ih]
    simp [clauseBits, nameBits, literalBits, frame_eq, bits_three, clB, P, litB, tup, lit,
      List.append_assoc]

/-- **The translator on OpenAI's unary code**: it outputs the frozen `formulaBits` of `toIS φ`. -/
theorem fn_bp (φ : OAI.BinPackingGames.Foundations.Target.Formula) : fn P (Complexity.formulaBits φ) = formulaBits (toIS φ) := by
  rw [bp_bits, fn_formula]
  simp [P, toIS, formulaBits, nameBits, frame_eq, clauses_map]

theorem sat_iff (φ : OAI.BinPackingGames.Foundations.Target.Formula) : (toIS φ).Satisfiable ↔ φ.Satisfiable := by
  have key : ∀ (b p : Bool), ((if p then b else !b) = true) ↔ b = p := by
    intro b p; cases b <;> cases p <;> simp
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun i => a i.val, fun cl hc => ?_⟩
    have := ha _ (List.mem_map.2 ⟨cl, hc, rfl⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      lit] at this
    simp only [OAI.BinPackingGames.Foundations.Target.Clause.eval, OAI.BinPackingGames.Foundations.Target.Literal.eval, Bool.or_eq_true, key]
    tauto
  · rintro ⟨a, ha⟩
    refine ⟨fun i => if h : i < φ.variables then a ⟨i, h⟩ else false, fun C hC => ?_⟩
    obtain ⟨cl, hc, rfl⟩ := List.mem_map.1 hC
    have := ha cl hc
    simp only [OAI.BinPackingGames.Foundations.Target.Clause.eval, OAI.BinPackingGames.Foundations.Target.Literal.eval, Bool.or_eq_true, key] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, lit,
      Fin.is_lt, dite_true, Fin.eta]
    tauto

noncomputable def translator : Turing.TM2ComputableInPolyTime Complexity.formulaBits formulaBits toIS :=
  TM2Transducer.ofWord (UnaryClauses.computable P) fn_bp

end IS

/-- **Cook–Levin to the frozen independent-sets 3SAT (O105).** Every language with a polynomial-time
verifier in OpenAI's sense reduces, by a polynomial-time `FinTM2` with finite stack alphabets whose output is
the frozen `formulaBits` code, to satisfiability of frozen independent-sets formulas. -/
theorem cookLevin_is (L : List Bool → Prop) (hL : Complexity.CookLevin.InNP L) :
    ∃ (r : List Bool → OAI.LargeIndependentSets.Formula)
      (cl : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) OAI.LargeIndependentSets.formulaBits r),
      (∀ k, Finite (cl.tm.Γ k)) ∧ ∀ x, L x ↔ (r x).Satisfiable := by
  obtain ⟨src, hfin⟩ := Complexity.CookLevin.Completeness.threeSATReduction L hL
  refine ⟨_, TM2Compose.Poly'.compPoly src.computation IS.translator,
    compPoly_finite _ _ hfin (sm_finite IS.P), fun x => ?_⟩
  rw [src.correct x, ← IS.sat_iff]
  rfl

end CookLevinFrozen

#print axioms CookLevinFrozen.cookLevin_ugt
#print axioms CookLevinFrozen.cookLevin_is
