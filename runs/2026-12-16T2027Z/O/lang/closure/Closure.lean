import Mathlib
import OAI.NumberTheory.Vojta.Statements
import Readings.LangA
import Readings.LangB
import Readings.LangC
import Readings.LangPinned

/-!
# Closure of the pinned Lang readings from the library's `Setup` (O167, family 383; run 2026-12-16T2027Z)

`lang_of_setup`: Lang's geometric conjecture in the library's vocabulary follows from any `Setup` (the structure
`OAI.NumberTheory.Vojta.geometric_and_arithmetic_setup` proves): over an algebraically closed `k` the descended
locus `E π ∅` equals `exceptionalUnion π ∅` (the field `PairFacts.geometric` along the identity square), and
`PairFacts.closed`, `PairFacts.ne_univ` give closed and proper. `locus_iff` unfolds `exceptionalUnion π ∅`.
`closure_A/B/C`: each reader's pinned claim from `Setup`. `Final.lean` (CI, imports the library) removes the
`Setup` hypothesis with `geometric_and_arithmetic_setup`.
-/

namespace Closure.Lang
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta

theorem lang_of_setup (hS : Setup) {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ sp k) (hp : Projective π) (hg : GeneralType π ∅) :
    IsClosed (exceptionalUnion π ∅) ∧ exceptionalUnion π ∅ ≠ Set.univ := by
  have PF := hS.projective π hp
  have : GeometricallyIntegral π := PF.alg_closed
  have hne : (∅ : Set X) ≠ Set.univ := by
    intro h
    obtain ⟨x⟩ := (IsIntegral.nonempty : Nonempty X)
    have : x ∈ (Set.univ : Set X) := Set.mem_univ x
    rw [← h] at this; exact this
  have GF := PF.geometric ∅ isClosed_empty hne
  have PFa := GF.pair (GF.pair_iff.mpr hg)
  have hE : E π ∅ = exceptionalUnion π ∅ := by
    have h := PFa.geometric (K := k) (IsPullback.id_horiz π)
    simpa using h
  rw [← hE]
  exact ⟨PFa.closed, PFa.ne_univ⟩

/-- Referee point (`REFEREE_DEFINITIONS.md`): `logCanonicalBundle` is `Classical.epsilon`, junk without a witness.
Under `Setup` it is a genuine log canonical bundle on every resolution that `GeneralType` quantifies over
(`LogFacts.canonical`), so `GeneralType π D` says: some resolution's `K_V + Δ`, a real line bundle with the
universal property, is big. -/
theorem generalType_genuine (hS : Setup) {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    (π : X ⟶ sp k) (D : Set X) (hg : GeneralType π D) :
    ∃ (V : Scheme.{0}) (f : V ⟶ X), Resolution π D f ∧
      IsLogCanonicalBundle (f ≫ π) (vanishing (f ⁻¹' D)) (logK π D f) ∧
      IsLine (logK π D f) ∧ Big (f ≫ π) (logK π D f) := by
  obtain ⟨V, f, hr, hb⟩ := hg
  obtain ⟨hint, hsm, hpr, hbir, hsnc⟩ := hr
  have PF := hS.projective (f ≫ π) hpr
  have : IsProper (f ≫ π) := PF.proper
  have LF := (hS.variety (f ≫ π)).log hsm
  have hc := LF.canonical _ (LF.snc _ hsnc)
  exact ⟨V, f, ⟨hint, hsm, hpr, hbir, hsnc⟩, (hc.2 _).mpr ⟨Iso.refl _⟩, hc.1, hb⟩

theorem locus_iff {k : Type} [Field k] {X : Scheme.{0}} (π : X ⟶ sp k) (x : X) :
    x ∈ exceptionalUnion π ∅ ↔ ∃ (Y : Scheme.{0}) (i : Y ⟶ X), IsIntegral Y ∧ IsClosedImmersion i ∧
      0 < topologicalKrullDim Y ∧ ¬ GeneralType (i ≫ π) ∅ ∧ x ∈ Set.range i := by
  unfold exceptionalUnion IsPositiveDimensionalSubvariety
  simp only [Set.mem_union, Set.mem_empty_iff_false, false_or, Set.mem_setOf_eq, Set.preimage_empty]
  constructor
  · rintro ⟨Y, i, ⟨h1, h2, h3⟩, _, h5, h6⟩
    exact ⟨Y, i, h1, h2, h3, h5, h6⟩
  · rintro ⟨Y, i, h1, h2, h3, h5, h6⟩
    refine ⟨Y, i, ⟨h1, h2, h3⟩, ?_, h5, h6⟩
    intro h
    obtain ⟨y⟩ := (IsIntegral.nonempty : Nonempty Y)
    have : y ∈ (Set.univ : Set Y) := Set.mem_univ y
    rw [← h] at this; exact this

theorem one_le_iff_pos' (d : WithBot ℕ∞) : 1 ≤ d ↔ 0 < d := by
  induction d using WithBot.recBotCoe with
  | bot => simp
  | coe n =>
    rw [show (1 : WithBot ℕ∞) = ((1 : ℕ∞) : WithBot ℕ∞) from rfl,
      show (0 : WithBot ℕ∞) = ((0 : ℕ∞) : WithBot ℕ∞) from rfl, WithBot.coe_le_coe, WithBot.coe_lt_coe]
    exact Order.one_le_iff_pos

theorem closure_A (hS : Setup) : type_of% @Readings.LangPinned.pinned_A := by
  intro k _ _ _ X π hvar hproj hgen
  have : IsIntegral X := hvar.integral
  have h := lang_of_setup hS π hproj hgen
  have heq : ReaderLA.exceptionalLocus (fun {k} [Field k] {Y} p => @GeneralType Y k _ p ∅) π =
      exceptionalUnion π ∅ := by
    ext x
    rw [locus_iff]
    simp only [ReaderLA.exceptionalLocus, Set.mem_iUnion]
    constructor
    · rintro ⟨Y, i, ⟨h1, h2⟩, h3, h4, h5⟩
      exact ⟨Y, i, h2, h1, h3, h4, h5⟩
    · rintro ⟨Y, i, h1, h2, h3, h4, h5⟩
      exact ⟨Y, i, ⟨h2, h1⟩, h3, h4, h5⟩
  rw [heq]; exact h

theorem closure_B (hS : Setup) : type_of% @Readings.LangPinned.pinned_B := by
  intro k _ _ _ X f hvar hproj hgen
  have : IsIntegral X := hvar.1
  have h := lang_of_setup hS f hproj hgen
  have heq : ReaderLB.exceptionalSet (fun {k} [Field k] {Y} p => @GeneralType Y k _ p ∅) f =
      exceptionalUnion f ∅ := by
    ext x
    rw [locus_iff]
    simp only [ReaderLB.exceptionalSet, ReaderLB.IsSubvariety, ReaderLB.PosDim, Set.mem_setOf_eq]
    constructor
    · rintro ⟨Y, i, ⟨h1, h2⟩, h3, h4, h5⟩
      exact ⟨Y, i, h1, h2, h3, h4, h5⟩
    · rintro ⟨Y, i, h1, h2, h3, h4, h5⟩
      exact ⟨Y, i, ⟨h1, h2⟩, h3, h4, h5⟩
  rw [heq]; exact h

theorem closure_C (hS : Setup) : type_of% @Readings.LangPinned.pinned_C := by
  intro k _ _ _ X f hvar hproj hgen
  have : IsIntegral X := hvar.1
  have h := lang_of_setup hS f hproj hgen
  have heq : ReaderLC.NonGenTypeLocus (fun {k} [Field k] {Y} p => @GeneralType Y k _ p ∅) f =
      exceptionalUnion f ∅ := by
    ext x
    rw [locus_iff]
    simp only [ReaderLC.NonGenTypeLocus, ReaderLC.IsSubvariety, Set.mem_setOf_eq, one_le_iff_pos']
    constructor
    · rintro ⟨Y, i, ⟨h1, h2⟩, h3, h4, h5⟩
      exact ⟨Y, i, h2, h1, h3, h4, h5⟩
    · rintro ⟨Y, i, h1, h2, h3, h4, h5⟩
      exact ⟨Y, i, ⟨h2, h1⟩, h3, h4, h5⟩
  rw [heq]; exact h

end Closure.Lang

#print axioms Closure.Lang.closure_A
#print axioms Closure.Lang.closure_B
#print axioms Closure.Lang.closure_C
#print axioms Closure.Lang.generalType_genuine
