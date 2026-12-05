import Closure.MCGapCore
import Closure.InB

/-!
# O155 reader B, `reading_maxcut_gap`: reader B's formula words in OpenAI's library language (run 2026-12-05T0228Z)

`InB.T (ReaderB.encCNF3 φ) = InB.fbits φ` (run 2026-12-04T1628Z); here `InB.fbits φ` is the library's
`formulaBits (toMC φ)`, so the library's 3SAT language (`MaxCutGames.BinaryLanguage.language`, the language of
`MaxCutGames.theorem11` and of `OAI.MCGap.gap_core`) holds of it exactly when reader B's formula is satisfiable.
-/

namespace MCB

open OAI OAI.MaxCutGames.BinaryFormula OAI.MaxCutGames.BinaryEncoding

theorem frm_eq_MC (l : List Bool) : InB.frm l = frame l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [InB.frm, frame, ih]

def litMC (l : ReaderB.Lit) : Literal := ⟨l.1, l.2⟩

def clMC (c : ReaderB.Clause3) : Clause := #v[litMC c.1, litMC c.2.1, litMC c.2.2]

def toMC (φ : ReaderB.CNF3) : Formula := ⟨φ.map clMC⟩

theorem fbits_eq_MC (φ : ReaderB.CNF3) : InB.fbits φ = formulaBits (toMC φ) := by
  unfold InB.fbits formulaBits toMC
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    simp only [List.flatMap_cons, List.map_cons, clausesBits, List.cons_append, List.append_assoc] at ih ⊢
    rw [← ih]
    simp [clauseBits, literalBits, clMC, litMC, InB.lit, nameBits, frm_eq_MC]

theorem litMC_eval (a : ℕ → Bool) (l : ReaderB.Lit) : (litMC l).eval a = true ↔ ReaderB.litHolds a l := by
  rcases l with ⟨v, s⟩
  cases s <;> cases h : a v <;> simp [Literal.eval, litMC, ReaderB.litHolds, h]

theorem toMC_sat (φ : ReaderB.CNF3) : (toMC φ).Satisfiable ↔ ReaderB.Sat φ := by
  simp only [Formula.Satisfiable, toMC, List.mem_map, ReaderB.Sat, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine exists_congr fun a => forall₂_congr fun c _ => ?_
  simp [Clause.eval, clMC, ReaderB.clause3Holds, ← litMC_eval, Bool.or_eq_true, or_assoc]

/-- **Reader B's formula words, through `InB.T`, are in the library's 3SAT language exactly when satisfiable.** -/
theorem lang_fbits (φ : ReaderB.CNF3) :
    MaxCutGames.BinaryLanguage.language (InB.fbits φ) ↔ ReaderB.Sat φ := by
  rw [fbits_eq_MC, ← toMC_sat]
  unfold MaxCutGames.BinaryLanguage.language
  rw [decodeFormula_encoded]
  simp

end MCB

#print axioms MCB.fbits_eq_MC
#print axioms MCB.lang_fbits
