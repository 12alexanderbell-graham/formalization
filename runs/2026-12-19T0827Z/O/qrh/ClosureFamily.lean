import Mathlib
import Readings.QRH
import Closure.QRHHecke
import ComparatorChallenges.DirichletSevenEighths
import ComparatorChallenges.QuasiRiemannHypothesis

/-! # Target O, O1 (quasi-RH): the readers' headline theorems from the three frozen statements (run 2026-12-19T0827Z)

Each reader's `reading_sep30` / `reading_oct5` is a conjunction of a Hecke, a Dirichlet and a ζ reading. Its three
frozen statements are the targets of three lines of the family: `OAI.SevenEighths.HeckeFamily.LFunction_ne_zero_of_seven_eighths_lt_re`
(O-qrh-hecke, this module's line; OpenAI's library restates the challenge), `OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re`
(O-qrh-dirichlet) and `OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re` (O-qrh-zeta), the last two imported here from
their comparator challenges. All three are taken with `type_of%`, never retyped. The coverage gate reports these
theorems ELSEWHERE on this line and `coverage_sweep.py` closes them for the family when the other two theorems are
targets of lines the row names. The Dirichlet and ζ steps repeat the term proofs of
`runs/2026-11-27T0628Z/O/qrh/closure/ClosureDirichlet.lean` and `ClosureZeta.lean`. -/

namespace TargetO.QRHFamily

theorem zeta_one_ne : riemannZeta 1 ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp)

theorem sep30_A (hh : type_of% @OAI.SevenEighths.HeckeFamily.LFunction_ne_zero_of_seven_eighths_lt_re)
    (hd : type_of% @OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re)
    (hz : type_of% @OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re) :
    type_of% @ReaderA.QRHReadingA.reading_sep30 :=
  TargetO.QRHHecke.sep30_A hh (fun N _ χ s hs hp => hd χ hs (fun ⟨a, b⟩ => hp a b)) (fun s hs _ => hz hs)

theorem oct5_A (hh : type_of% @OAI.SevenEighths.HeckeFamily.LFunction_ne_zero_of_seven_eighths_lt_re)
    (hd : type_of% @OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re)
    (hz : type_of% @OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re) :
    type_of% @ReaderA.QRHReadingA.reading_oct5 :=
  TargetO.QRHHecke.oct5_A hh (fun N _ χ _ s hs hp => hd χ (by linarith) (fun ⟨a, b⟩ => hp a b))
    (fun s hs _ => hz (by linarith))

theorem sep30_B (hh : type_of% @OAI.SevenEighths.HeckeFamily.LFunction_ne_zero_of_seven_eighths_lt_re)
    (hd : type_of% @OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re)
    (hz : type_of% @OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re) :
    type_of% @ReaderB.reading_sep30 :=
  TargetO.QRHHecke.sep30_B hh (fun N _ χ s hs hp => hd χ hs (fun ⟨a, b⟩ => hp.elim (· a) (· b)))
    (fun s hs _ => hz hs)

theorem oct5_B (hh : type_of% @OAI.SevenEighths.HeckeFamily.LFunction_ne_zero_of_seven_eighths_lt_re)
    (hd : type_of% @OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re)
    (hz : type_of% @OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re) :
    type_of% @ReaderB.reading_oct5 :=
  TargetO.QRHHecke.oct5_B hh (fun N _ χ _ s hs hp => hd χ (by linarith) (fun ⟨a, b⟩ => hp.elim (· a) (· b)))
    (fun s hs _ => hz (by linarith))

theorem sep30_C (hh : type_of% @OAI.SevenEighths.HeckeFamily.LFunction_ne_zero_of_seven_eighths_lt_re)
    (hd : type_of% @OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re)
    (hz : type_of% @OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re) :
    type_of% @ReaderC.QRHReadingC.reading_sep30 :=
  TargetO.QRHHecke.sep30_C hh (fun N _ χ s hs hp => hd χ hs (fun ⟨a, b⟩ => hp b a)) (fun s hs _ => hz hs)

theorem oct5_C (hh : type_of% @OAI.SevenEighths.HeckeFamily.LFunction_ne_zero_of_seven_eighths_lt_re)
    (hd : type_of% @OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re)
    (hz : type_of% @OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re) :
    type_of% @ReaderC.QRHReadingC.reading_oct5 :=
  TargetO.QRHHecke.oct5_C hh (fun N _ χ s _ hs hp => hd χ (by linarith) (fun ⟨a, b⟩ => hp b a))
    (fun s hs _ => hz (by linarith))

end TargetO.QRHFamily

#print axioms TargetO.QRHFamily.sep30_A
#print axioms TargetO.QRHFamily.oct5_A
#print axioms TargetO.QRHFamily.sep30_B
#print axioms TargetO.QRHFamily.oct5_B
#print axioms TargetO.QRHFamily.sep30_C
#print axioms TargetO.QRHFamily.oct5_C
