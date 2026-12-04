import Closure.InB
import Closure.VertexCover
import ComparatorChallenges.MinUncut

/-!
# O155 reader B's input bridge, against the frozen formula words of `MinUncut` and `VertexCover`

`InB.fbits φ` is the frozen `MinUncut` word of the formula `toMU φ` (`fbits_eq_MU`), which is satisfiable exactly
when reader B's `φ` is (`toMU_sat`); and `fbits φ` is a YES word of the frozen `VertexCover.ThreeSAT` exactly when
`φ` is satisfiable (`vc_threeSAT_fbits`, through `ClosureVertexCover.threeSAT_encode`). With `InB.T_spec` and
`InB.computable` this is the input translator (`BridgeIn` for reader B) of the Min-UnCut and VC readings.
-/

namespace InBFrozen

open InB

theorem frm_eq_MU (l : List Bool) : frm l = OAI.MinUncutGames.BinaryEncoding.frame l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [frm, OAI.MinUncutGames.BinaryEncoding.frame, ih]

theorem frm_eq_UG (l : List Bool) : frm l = OAI.UniqueGames.BinaryEncoding.frame l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [frm, OAI.UniqueGames.BinaryEncoding.frame, ih]

/-! ## Min-UnCut -/

section MU
open OAI.MinUncutGames.BinaryFormula OAI.MinUncutGames.BinaryEncoding

def litMU (l : ReaderB.Lit) : Literal := ⟨l.1, l.2⟩

def clMU (c : ReaderB.Clause3) : Clause := #v[litMU c.1, litMU c.2.1, litMU c.2.2]

/-- Reader B's formula as a frozen `MinUncut` formula. -/
def toMU (φ : ReaderB.CNF3) : Formula := ⟨φ.map clMU⟩

theorem lit_eq_MU (l : ReaderB.Lit) : lit l = literalBits (litMU l) := by
  simp [lit, literalBits, litMU, nameBits, frm_eq_MU]

theorem fbits_eq_MU (φ : ReaderB.CNF3) : fbits φ = formulaBits (toMU φ) := by
  unfold fbits formulaBits toMU
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    simp only [List.flatMap_cons, List.map_cons, clausesBits, List.cons_append, List.append_assoc] at ih ⊢
    rw [← ih]
    simp [clauseBits, clMU, lit_eq_MU]

theorem litMU_eval (a : ℕ → Bool) (l : ReaderB.Lit) : (litMU l).eval a = true ↔ ReaderB.litHolds a l := by
  rcases l with ⟨v, s⟩
  cases s <;> cases h : a v <;> simp [Literal.eval, litMU, ReaderB.litHolds, h]

theorem toMU_sat (φ : ReaderB.CNF3) : (toMU φ).Satisfiable ↔ ReaderB.Sat φ := by
  simp only [Formula.Satisfiable, toMU, List.mem_map, ReaderB.Sat, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine exists_congr fun a => forall₂_congr fun c _ => ?_
  simp [Clause.eval, clMU, ReaderB.clause3Holds, ← litMU_eval, Bool.or_eq_true, or_assoc]

end MU

/-! ## Vertex cover (OpenAI's `UniqueGames` formula words) -/

section VC
open OAI.UniqueGames.BinaryFormula OAI.UniqueGames.BinaryEncoding

def litVC (l : ReaderB.Lit) : Literal := ⟨l.1, l.2⟩

def clVC (c : ReaderB.Clause3) : Clause := #v[litVC c.1, litVC c.2.1, litVC c.2.2]

def toVC (φ : ReaderB.CNF3) : Formula := ⟨φ.map clVC⟩

theorem fbits_eq_VC (φ : ReaderB.CNF3) : fbits φ = ClosureVertexCover.encodeFormula (toVC φ) := by
  unfold fbits ClosureVertexCover.encodeFormula toVC
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    simp only [List.flatMap_cons, List.map_cons, ClosureVertexCover.clausesBits, List.cons_append,
      List.append_assoc] at ih ⊢
    rw [← ih]
    simp [ClosureVertexCover.clauseBits, ClosureVertexCover.literalBits, clVC, litVC, lit, nameBits, frm_eq_UG]

theorem litVC_eval (a : ℕ → Bool) (l : ReaderB.Lit) : (litVC l).eval a = true ↔ ReaderB.litHolds a l := by
  rcases l with ⟨v, s⟩
  cases s <;> cases h : a v <;> simp [Literal.eval, litVC, ReaderB.litHolds, h]

theorem toVC_sat (φ : ReaderB.CNF3) : (toVC φ).Satisfiable ↔ ReaderB.Sat φ := by
  simp only [Formula.Satisfiable, toVC, List.mem_map, ReaderB.Sat, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine exists_congr fun a => forall₂_congr fun c _ => ?_
  simp [Clause.eval, clVC, ReaderB.clause3Holds, ← litVC_eval, Bool.or_eq_true, or_assoc]

/-- **Reader B's formula words, translated, are exactly the frozen VC 3SAT's YES words of satisfiable formulas.** -/
theorem vc_threeSAT_fbits (φ : ReaderB.CNF3) : OAI.VertexCover.ThreeSAT (fbits φ) ↔ ReaderB.Sat φ := by
  rw [fbits_eq_VC, ClosureVertexCover.threeSAT_encode, toVC_sat]

end VC

end InBFrozen

#print axioms InBFrozen.fbits_eq_MU
#print axioms InBFrozen.toMU_sat
#print axioms InBFrozen.vc_threeSAT_fbits
