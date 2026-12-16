import Mathlib
import OAI.NumberTheory.Vojta.Statements
import Readings.LangA
import Readings.LangB
import Readings.LangC

/-!
# Pinned readings of Lang's geometric conjecture (O167, family 383; run 2026-12-16T2027Z)

The brief (`runs/2026-12-16T2027Z/O/lang/BRIEF.md`, committed before the readers) fixed two notions as parameters,
because Mathlib defines neither: `IsProj` (projective over `k`) and `GenType` (of general type). Each reader's
claim `reading_lang` is therefore universally quantified over them. The claim the paper makes is that statement at
the paper's notions; here they are pinned to the outside library's definitions (`OAI.NumberTheory.Vojta.Projective`,
and `GeneralType · ∅`, general type with empty boundary, as the source says: "For D = ∅ it gives the usual notion of
general type"). Each pinned claim is the reader's own statement with exactly these two arguments supplied
(`type_of%`), nothing restated by hand. Whether the library's two definitions mean "projective" and "of general
type" is a judgment link of its own (recorded in `validation/EXTERNAL_O.md`, row O167), not checked here.
-/

namespace Readings.LangPinned
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta

theorem pinned_A : type_of% (@ReaderLA.reading_lang (fun {k} [Field k] {X} π => @Projective X _ π)
    (fun {k} [Field k] {Y} p => @GeneralType Y k _ p ∅)) := sorry

theorem pinned_B : type_of% (@ReaderLB.reading_lang (fun {k} [Field k] {X} π => @Projective X _ π)
    (fun {k} [Field k] {Y} p => @GeneralType Y k _ p ∅)) := sorry

theorem pinned_C : type_of% (@ReaderLC.reading_lang (fun {k} [Field k] {X} π => @Projective X _ π)
    (fun {k} [Field k] {Y} p => @GeneralType Y k _ p ∅)) := sorry

end Readings.LangPinned
