import Mathlib
import OAI.Yamabe.FourSphere
import ComparatorChallenges.SmoothPoincare
import Readings.SPA
import Readings.SPB
import Readings.SPC
import Closure.SPLemmas

/-!
# Closure (target O, smooth four-dimensional Poincaré): readings A, B, C from OpenAI's statements

Hypothesis throughout: OpenAI's intermediate statement `OAI.Yamabe.ExoticFourSphereExists`
(OAI/Yamabe/FourSphere.lean), which the solution proves as `OAI.Yamabe.exotic_four_sphere_exists`
(OAI/Yamabe/ExoticSphere.lean, not built here).

* `X_reading_exotic`: the exotic `X` itself; Hausdorff, second countable, compact (and connected,
  for reader B) are transported from `S⁴` along the homeomorphism.
* `X_reading_spc4_false`: a homeomorphism is a homotopy equivalence, so `X` refutes the conjecture.
* `X_reading_other_structure`: the atlas of `X` moved onto the carrier of `S⁴` along the
  homeomorphism (`Transport.charts`, Closure/SPLemmas); `X` is diffeomorphic to the result
  (`Transport.diffeo`), so a diffeomorphism from it to the standard `S⁴` would give one from `X`.
  Reader A's `reading_other_structure` is FALSE as written (its bound atlas `c` is a local instance
  and becomes the target's atlas too): `A_reading_other_structure_false` proves its negation, and
  `A_reading_other_structure_intended` proves the statement with the standard atlas named.
* `X_frozen_of_reading`: the reader's negated conjecture implies OpenAI's frozen
  `¬ SmoothConjectureFor 4` (every reader's conjecture has more hypotheses than the frozen one),
  at universe 0 and, through `ULift` and `Transport`, at every universe.

Not attempted (by design): proving a reader's `reading_spc4_false` from the frozen
`smooth_dimension_four_false` alone. The frozen conjecture asks only for Hausdorff (no
compactness, no second countability), so its counterexample need not be closed; turning it into a
reader's counterexample needs "a Hausdorff manifold homotopy equivalent to `S⁴` is compact"
(a top-homology argument), which Mathlib does not have.
-/

open scoped Manifold ContDiff ContinuousMap

universe u

namespace TargetO.SmoothPoincare

open Transport

/-- The round four-sphere of every reading (and of OpenAI's `Sphere4`, up to `4 + 1 = 5`). -/
abbrev S4 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1

/-- OpenAI's hypothesis, unpacked, with `Fin 5` in place of `Fin (4 + 1)` (definitional). -/
theorem exotic_data (H : OAI.Yamabe.ExoticFourSphereExists) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) X),
      IsManifold (𝓡 4) ∞ X ∧ Nonempty (X ≃ₜ S4) ∧ ¬ Nonempty (X ≃ₘ⟮𝓡 4, 𝓡 4⟯ S4) := H

instance connectedSpace_S4 : ConnectedSpace S4 :=
  isConnected_iff_connectedSpace.mp (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast (by norm_num : 1 < 5))
    0 zero_le_one)

/-- What a space homeomorphic to `S⁴` inherits. -/
theorem closed_of_homeo {X : Type} [TopologicalSpace X] (e : X ≃ₜ S4) :
    T2Space X ∧ SecondCountableTopology X ∧ CompactSpace X ∧ ConnectedSpace X :=
  ⟨e.symm.t2Space, e.secondCountableTopology, e.symm.compactSpace,
    e.symm.surjective.connectedSpace e.symm.continuous⟩

/-! ## Reader A -/

theorem A_reading_exotic (H : OAI.Yamabe.ExoticFourSphereExists) :
    type_of% @ReaderSPA.reading_exotic := by
  obtain ⟨X, t, c, hm, ⟨e⟩, hd⟩ := exotic_data H
  obtain ⟨h1, h2, h3, -⟩ := closed_of_homeo e
  exact ⟨X, t, c, ⟨hm, h1, h2, h3⟩, ⟨e⟩, hd⟩

theorem A_reading_spc4_false (H : OAI.Yamabe.ExoticFourSphereExists) :
    type_of% @ReaderSPA.reading_spc4_false := by
  intro hc
  obtain ⟨X, t, c, hm, ⟨e⟩, hd⟩ := exotic_data H
  obtain ⟨h1, h2, h3, -⟩ := closed_of_homeo e
  have : ReaderSPA.IsClosedSmooth4Manifold X := ⟨hm, h1, h2, h3⟩
  exact hd (hc X (Nonempty.intro e.toHomotopyEquiv))

/-- **Reader A's `reading_other_structure` is false as written.** In its statement
`∃ c : ChartedSpace E4 S4, IsManifold (𝓡 4) ∞ (S4With c) ∧ IsEmpty (S4With c ≃ₘ⟮𝓡 4, 𝓡 4⟯ S4)`
the bound atlas `c` is a local instance, so the target `S4` of the diffeomorphism is elaborated
with `c` itself, not with the standard stereographic atlas (the instance argument of `S4` in the
elaborated statement is the bound variable `c`). The identity is then a diffeomorphism
`S4With c ≃ₘ (S4, c)`, so the `IsEmpty` conjunct fails for every `c`. -/
theorem A_reading_other_structure_false : ¬ type_of% @ReaderSPA.reading_other_structure := by
  rintro ⟨c, -, he⟩
  exact he.false (Diffeomorph.refl (𝓡 4) (ReaderSPA.S4With c) ∞)

/-- The standard (stereographic) atlas of reader A's `S4`, named so that it can be referred to
under a binder that is itself a `ChartedSpace E4 S4`. -/
@[reducible] noncomputable def A_stdCharts : ChartedSpace ReaderSPA.E4 ReaderSPA.S4 := inferInstance

/-- Reader A's claim 3 as its docstring and comment block describe it ("not diffeomorphic to
`S⁴` with its standard (stereographic) smooth structure"), with the target's atlas named
explicitly. This is NOT the reading's elaborated statement (see `A_reading_other_structure_false`). -/
theorem A_reading_other_structure_intended (H : OAI.Yamabe.ExoticFourSphereExists) :
    ∃ c : ChartedSpace ReaderSPA.E4 ReaderSPA.S4,
      IsManifold (𝓡 4) ∞ (ReaderSPA.S4With c) ∧
      IsEmpty (@Diffeomorph ℝ _ ReaderSPA.E4 _ _ ReaderSPA.E4 _ _ ReaderSPA.E4 _ ReaderSPA.E4 _
        (𝓡 4) (𝓡 4) (ReaderSPA.S4With c) _ _ ReaderSPA.S4 _ A_stdCharts ∞) := by
  obtain ⟨X, t, c, hm, ⟨e⟩, hd⟩ := exotic_data H
  -- (no `let` of the atlas: a local `ChartedSpace` on `S4` would shadow the standard one)
  let e' : X ≃ₜ ReaderSPA.S4With (charts (H := ReaderSPA.E4) e) := e
  exact ⟨charts e, isManifold (𝓡 4) ∞ e', isEmpty_diffeo (Z := ReaderSPA.S4) (𝓡 4) ∞ e' hd⟩

/-! ## Reader B -/

theorem B_reading_exotic (H : OAI.Yamabe.ExoticFourSphereExists) :
    type_of% @ReaderSPB.reading_exotic := by
  obtain ⟨X, t, c, hm, ⟨e⟩, hd⟩ := exotic_data H
  obtain ⟨h1, h2, h3, h4⟩ := closed_of_homeo e
  exact ⟨@ReaderSPB.ClosedSmooth4.mk X t h1 h2 h3 h4 c hm, ⟨e⟩, hd⟩

theorem B_reading_spc4_false (H : OAI.Yamabe.ExoticFourSphereExists) :
    type_of% @ReaderSPB.reading_spc4_false := by
  intro hc
  obtain ⟨X, t, c, hm, ⟨e⟩, hd⟩ := exotic_data H
  obtain ⟨h1, h2, h3, h4⟩ := closed_of_homeo e
  exact hd (hc (@ReaderSPB.ClosedSmooth4.mk X t h1 h2 h3 h4 c hm)
    (Nonempty.intro e.toHomotopyEquiv))

theorem B_reading_other_structure (H : OAI.Yamabe.ExoticFourSphereExists) :
    type_of% @ReaderSPB.reading_other_structure := by
  obtain ⟨X, t, c, hm, ⟨e⟩, hd⟩ := exotic_data H
  exact ⟨charts (H := ReaderSPB.E4) e, isManifold (𝓡 4) ∞ e, not_nonempty_diffeo (𝓡 4) ∞ e hd⟩

/-! ## Reader C -/

theorem C_reading_exotic (H : OAI.Yamabe.ExoticFourSphereExists) :
    type_of% @ReaderSPC.reading_exotic := by
  obtain ⟨X, t, c, hm, ⟨e⟩, hd⟩ := exotic_data H
  obtain ⟨h1, h2, h3, -⟩ := closed_of_homeo e
  exact ⟨X, t, c, ⟨hm, h1, h2, h3⟩, ⟨e⟩, hd⟩

theorem C_reading_spc4_false (H : OAI.Yamabe.ExoticFourSphereExists) :
    type_of% @ReaderSPC.reading_spc4_false := by
  intro hc
  obtain ⟨X, t, c, hm, ⟨e⟩, hd⟩ := exotic_data H
  obtain ⟨h1, h2, h3, -⟩ := closed_of_homeo e
  exact hd (hc X ⟨hm, h1, h2, h3⟩ e.toHomotopyEquiv)

theorem C_reading_other_structure (H : OAI.Yamabe.ExoticFourSphereExists) :
    type_of% @ReaderSPC.reading_other_structure := by
  obtain ⟨X, t, c, hm, ⟨e⟩, hd⟩ := exotic_data H
  let e' : X ≃ₜ ReaderSPC.S4' := e
  let r : ReaderSPC.S4' ≃ₜ S4 := Homeomorph.refl S4
  exact ⟨charts (H := EuclideanSpace ℝ (Fin 4)) e',
    ⟨isManifold (𝓡 4) ∞ e', r.symm.t2Space, r.secondCountableTopology, r.symm.compactSpace⟩,
    ⟨r⟩, not_nonempty_diffeo (𝓡 4) ∞ e' hd⟩

/-! ## Frozen statement from each reader's negated conjecture -/

theorem A_frozen_of_reading (h : type_of% @ReaderSPA.reading_spc4_false) :
    type_of% @OAI.Geometry.SmoothPoincare.smooth_dimension_four_false.{0} := by
  intro hf
  apply h
  intro M _ _ hM hhe
  obtain ⟨hm, h1, h2, h3⟩ := hM
  obtain ⟨d⟩ : Nonempty (M ≃ₕ S4) := hhe
  exact hf M d

theorem B_frozen_of_reading (h : type_of% @ReaderSPB.reading_spc4_false) :
    type_of% @OAI.Geometry.SmoothPoincare.smooth_dimension_four_false.{0} := by
  intro hf
  apply h
  intro M hhe
  obtain ⟨d⟩ := hhe
  exact hf M.carrier d

theorem C_frozen_of_reading (h : type_of% @ReaderSPC.reading_spc4_false) :
    type_of% @OAI.Geometry.SmoothPoincare.smooth_dimension_four_false.{0} := by
  intro hf
  apply h
  intro M _ _ hM d
  obtain ⟨hm, h1, h2, h3⟩ := hM
  exact hf M d

/-- The frozen conjecture at any universe implies it at universe 0: lift `M : Type` to
`ULift M`, carrying the atlas along `Homeomorph.ulift.symm`. -/
theorem conj_zero_of_conj (hf : OAI.Geometry.SmoothPoincare.SmoothConjectureFor.{u} 4) :
    OAI.Geometry.SmoothPoincare.SmoothConjectureFor.{0} 4 := by
  intro M _ _ _ _ he
  let e : M ≃ₜ ULift.{u} M := Homeomorph.ulift.symm
  let _ := charts (H := EuclideanSpace ℝ (Fin 4)) e
  have : IsManifold (𝓡 4) ∞ (ULift.{u} M) := isManifold (𝓡 4) ∞ e
  have : T2Space (ULift.{u} M) := e.t2Space
  obtain ⟨d⟩ := hf (ULift.{u} M) (e.symm.toHomotopyEquiv.trans he)
  exact ⟨(diffeo (𝓡 4) ∞ e).trans d⟩

theorem A_frozen_of_reading_univ (h : type_of% @ReaderSPA.reading_spc4_false) :
    type_of% @OAI.Geometry.SmoothPoincare.smooth_dimension_four_false.{u} :=
  fun hf => A_frozen_of_reading h (conj_zero_of_conj hf)

theorem B_frozen_of_reading_univ (h : type_of% @ReaderSPB.reading_spc4_false) :
    type_of% @OAI.Geometry.SmoothPoincare.smooth_dimension_four_false.{u} :=
  fun hf => B_frozen_of_reading h (conj_zero_of_conj hf)

theorem C_frozen_of_reading_univ (h : type_of% @ReaderSPC.reading_spc4_false) :
    type_of% @OAI.Geometry.SmoothPoincare.smooth_dimension_four_false.{u} :=
  fun hf => C_frozen_of_reading h (conj_zero_of_conj hf)

end TargetO.SmoothPoincare

#print axioms TargetO.SmoothPoincare.A_reading_spc4_false
#print axioms TargetO.SmoothPoincare.A_reading_exotic
#print axioms TargetO.SmoothPoincare.A_reading_other_structure_false
#print axioms TargetO.SmoothPoincare.A_reading_other_structure_intended
#print axioms TargetO.SmoothPoincare.B_reading_spc4_false
#print axioms TargetO.SmoothPoincare.B_reading_exotic
#print axioms TargetO.SmoothPoincare.B_reading_other_structure
#print axioms TargetO.SmoothPoincare.C_reading_spc4_false
#print axioms TargetO.SmoothPoincare.C_reading_exotic
#print axioms TargetO.SmoothPoincare.C_reading_other_structure
#print axioms TargetO.SmoothPoincare.A_frozen_of_reading
#print axioms TargetO.SmoothPoincare.B_frozen_of_reading
#print axioms TargetO.SmoothPoincare.C_frozen_of_reading
#print axioms TargetO.SmoothPoincare.A_frozen_of_reading_univ
#print axioms TargetO.SmoothPoincare.B_frozen_of_reading_univ
#print axioms TargetO.SmoothPoincare.C_frozen_of_reading_univ
