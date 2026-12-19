import Closure.CPFiberOrder

/-!
# O143 reader B's "no locally CAT(0) metric" corollary, modulo the metric Cartan–Hadamard theorem
(run 2026-12-19T0227Z)

Reader B's `reading_no_local_cat0`: OpenAI's manifold has no locally CAT(0) length metric inducing its
topology. The manuscript derives it from the CAT(0) obstruction through the metric Cartan–Hadamard
theorem: the universal cover of a compact connected space with a locally CAT(0) length metric,
with the lifted length metric, is a proper CAT(0) space on which `π₁` acts properly and cocompactly
by deck isometries (Bridson–Haefliger II.4.1 and I.8.4; Mathlib has neither, nor universal covers).
`MetricCartanHadamardB` names that theorem in reader B's terms; `closure_B_reading_no_local_cat0`
derives reader B's reading from it and `closure_B_reading_no_cat0_action`'s ingredients
(`no_proper_cocompact`, `fiberInfiniteOrder`).
-/

open Set

set_option linter.style.haveILetI false

namespace CPCat0

open OAI.ThreeManifold

/-- **Named classical input** (metric Cartan–Hadamard, Bridson–Haefliger II.4.1, with the deck
action of `π₁` on the universal cover, I.8.4), in reader B's terms: a compact connected space with a
locally CAT(0) length metric inducing its topology has, at every base point, a proper cocompact
isometric action of its fundamental group on a nonempty proper CAT(0) space. -/
def MetricCartanHadamardB : Prop :=
  ∀ (M : Type) (t : TopologicalSpace M), @CompactSpace M t → @ConnectedSpace M t →
    ∀ d : MetricSpace M, d.toUniformSpace.toTopologicalSpace = t →
      @ReaderB.Conj.IsLengthMetric M d → @ReaderB.Conj.IsLocallyCAT0 M d →
      ∀ x₀ : M, ∃ (X : Type) (_ : MetricSpace X) (_ : ProperSpace X) (_ : Nonempty X),
        ReaderB.Conj.IsCAT0 X ∧
          ∃ ρ : @FundamentalGroup M t x₀ →* (X ≃ᵢ X),
            ReaderB.Conj.ProperCocompact (@FundamentalGroup M t x₀) X ρ

/-- Reader B's "no locally CAT(0) metric" corollary, for OpenAI's manifold, given the metric
Cartan–Hadamard theorem. -/
theorem closure_B_reading_no_local_cat0 (hCH : MetricCartanHadamardB) :
    type_of% @ReaderB.Conj.reading_no_local_cat0 := by
  obtain ⟨M, t, c, hm, h1, h2, h3, h4, h5, h6, h7, hact⟩ := closure_B_reading_no_cat0_action_outright
  refine ⟨M, t, c, hm, h1, h2, h3, h4, h5, h6, h7, fun d hd ⟨hL, hC⟩ => ?_⟩
  -- any base point
  obtain ⟨x₀⟩ := h3.toNonempty
  obtain ⟨X, _, _, _, hX, ρ, hρ⟩ := hCH M t h2 h3 d hd hL hC x₀
  exact hact x₀ X inferInstance inferInstance inferInstance hX ρ hρ

end CPCat0

#print axioms CPCat0.closure_B_reading_no_local_cat0
