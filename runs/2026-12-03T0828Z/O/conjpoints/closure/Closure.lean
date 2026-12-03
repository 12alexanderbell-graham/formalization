import Readings.conjpoints
import ComparatorChallenges.ConjugatePoints

/-!
# Closure of family `conjpoints` (target O, challenge `ConjugatePoints`, scope document 358)

Frozen theorem used: `OAI.ThreeManifold.main_theorem : MainStatement` (only this one exists).

## Links, reader theorem → status

Reader A (`ReaderA.ConjPoints`)
* `reading_thm_main` — closed MODULO two named bridges (c): `closure_A_reading_thm_main
  (hF : BridgeA_noConj) (hB : BridgeA_nonpos)`, from `main_theorem`. Proven unconditionally in
  this file: the frozen manifold with the transported charts `euclCharts` (frozen charts composed
  with `Lin : (Fin 3 → ℝ) ≃L EuclideanSpace ℝ (Fin 3)`) is an `IsManifold (𝓡 3) ∞` manifold
  (`euclCharts_isManifold`), T2/compact/connected/boundaryless, and reader-A orientable
  (`orient_A`, from `OrientedAtlas` by conjugating Jacobians with `Lin`, `LinearMap.det_conj`).
  Missing: the metric-level bridges (`BridgeA_noConj`: frozen metric + `NoConjugatePoints` ⇒
  reader-A coordinate metric + reader-A no conjugate points, needs "linearized geodesic equation
  along a geodesic ⇔ `D²J + R(J,γ')γ' = 0`" and `C²` ⇒ `C^∞` bootstrapping of the Jacobi ODE;
  `BridgeA_nonpos`: gluing a tensor-law coordinate family into a `ContMDiffRiemannianMetric` and
  `Lin`-invariance of the coordinate curvature). Mathlib has no Levi-Civita connection, no
  Jacobi-field theory, and no gluing lemma from chart data to a `ContMDiff` hom-bundle section.
* `reading_abstract_conjpoints` — same statement as `reading_thm_main`; closed modulo the same
  bridges (`closure_A_reading_abstract_conjpoints`).
* `reading_thm_main_strong_obstruction` — (c) no frozen statement for the CAT(0) clauses
  (no proper cocompact CAT(0) action of `π₁`, no locally CAT(0) length metric); DISCLOSED as
  excluded by scope document 358 ("CAT(0) consequences are not included"). Its first three
  conjuncts are those of `reading_thm_main` (closed modulo the bridges).
* `reading_thm_main_no_focal` — (c) no frozen statement for "admits no metric without focal
  points"; DISCLOSED as excluded by 358 ("no-focal-points … consequences are not included").
* `reading_nonpos_implies_noConj`, `reading_noFocal_implies_noConj` — (c) no frozen statement;
  general background facts (Cartan–Hadamard/Rauch comparison; focal ⇒ conjugate), not results of
  the paper; 358 does not mention them (undisclosed, but they are cited classical facts, not
  claims of the formalized result).

Reader B (`ReaderB.Conj`)
* `reading_thm_main` — closed MODULO `BridgeB_noConj`, `BridgeB_nonpos`
  (`closure_B_reading_thm_main`); manifold, closedness, orientation (`orient_B`) proven.
  Missing: metric transport `h.g p v w = g.inner p (Lin.symm v) (Lin.symm w)` with smooth chart
  components, "variation field of a geodesic variation is a frozen Jacobi field" (differentiate
  the geodesic equation in the variation parameter), and the backward gluing/tensoriality.
* `reading_abstract` — closed modulo the same bridges (`closure_B_reading_abstract`,
  `¬∃` ↔ `∀¬`).
* `reading_no_focal` — (c) no frozen statement (no-focal clause), DISCLOSED exclusion of 358.
* `reading_no_cat0_action`, `reading_no_local_cat0` — (c) no frozen statement (CAT(0)),
  DISCLOSED exclusion of 358; main conjuncts as in `reading_thm_main`.

Reader C (`ReaderC`)
* `reading_thm_main` — (b) GAP PROVED: the reading is false
  (`closure_C_reading_thm_main_false`). It quantifies universally over the abstract predicates
  `NoConj`, `NoFocal`; instantiating `NoConj := fun _ _ _ _ => False` refutes it. (Reader defect:
  the parameters can be instantiated wrongly. Even with the intended predicates it would also
  carry the no-focal clause, which 358 excludes.) Its orientation clause does follow from the
  frozen one (`orient_C`).

## Audit of the frozen statement

* Curvature convention (checked by hand, index placement checked in Lean):
  `christoffel g c x i j k = Γ^i_{jk} = ½ g^{il}(∂_j g_{lk} + ∂_k g_{lj} − ∂_l g_{jk})`;
  `curvatureCoefficient l k i j = ∂_iΓ^l_{jk} − ∂_jΓ^l_{ik} + Γ^l_{ia}Γ^a_{jk} − Γ^l_{ja}Γ^a_{ik}`,
  the `∂_l`-coefficient of `R(∂_i,∂_j)∂_k` for `R(X,Y) = ∇_X∇_Y − ∇_Y∇_X − ∇_[X,Y]`; so
  `curvatureTerm u v w = R(u,v)w` and `Σ g_ij (R(u,v)v)^i u^j = ⟨R(u,v)v,u⟩ = K(u,v)·|u∧v|²`:
  the usual convention, `≤ 0` is `K ≤ 0`, and the Jacobi equation `D²J + R(J,γ')γ' = 0` has the
  matching sign. Lean: `curvatureCoefficient_antisymm` (`R(u,v) = −R(v,u)`) and
  `curvatureTerm_self` (the numerator vanishes on dependent pairs, so the division-free
  `∀ u v` form adds no constraint). Not done in Lean: an explicit round-sphere chart (needs a
  constructed `ContMDiffRiemannianMetric` with non-constant coefficients).
* Non-vacuity of `NoConjugatePoints`' hypotheses: `const_isGeodesicOn` (constant curve, `U = ℝ`),
  `linear_isJacobiFieldOn` (`J s = s • v` along it, a nonzero Jacobi field for `v ≠ 0`,
  `linear_field_ne_zero`), `zero_isJacobiFieldOn`. So the clause ranges over a nonempty class
  including nonzero fields; it does not collapse the theorem to its negative half. (That some
  metric HAS conjugate points, i.e. the clause is not true for every metric, is not proved here.)
* Atlas: all frozen chart conditions use `atlas E3 M`, the given atlas. `OrientedAtlas` says the
  given atlas is oriented: stronger than orientable, harmless for an existence statement, and it
  implies each reader's orientability (proved: `orient_A/B/C`). Curvature, geodesic and Jacobi
  conditions are tensorial, so given-atlas vs maximal-atlas quantification agree mathematically
  (reader A: given atlas; B: `chartAt` charts; C: maximal atlas).
* Model space: frozen `E3 = Fin 3 → ℝ` (sup norm), readers `EuclideanSpace ℝ (Fin 3)`; bridged by
  `euclCharts` (proved smooth). Frozen also asserts `SecondCountableTopology` (extra, stronger).
* Frozen `NoConjugatePoints` quantifies over all open intervals `U` (including `ℝ` and constant
  geodesics), so it implies the readers' complete-geodesic versions (this is the direction the
  existence clause needs, packed in the `…_noConj` bridges).
-/

set_option linter.unusedSectionVars false

namespace ConjPointsClosure

open Set
open scoped ContDiff Manifold

/-! ## 1. Audit of the frozen statement -/

section Audit

open OAI.ThreeManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]

/-- Index placement check: `R(u,v) = -R(v,u)`. -/
theorem curvatureCoefficient_antisymm (g : SmoothMetric M) (c : OpenPartialHomeomorph M E3)
    (x : E3) (l k i j : Fin 3) :
    curvatureCoefficient g c x l k i j = - curvatureCoefficient g c x l k j i := by
  simp only [curvatureCoefficient, Finset.sum_sub_distrib]
  ring

theorem sum_antisymm_eq_zero (A : Fin 3 → Fin 3 → ℝ) (hA : ∀ i j, A i j = - A j i) (u : E3) :
    ∑ i : Fin 3, ∑ j : Fin 3, A i j * u i * u j = 0 := by
  have h : ∑ i : Fin 3, ∑ j : Fin 3, A i j * u i * u j =
      - ∑ i : Fin 3, ∑ j : Fin 3, A i j * u i * u j := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hA]; ring
  linarith

/-- The sectional numerator `⟨R(u,v)v,u⟩` vanishes on dependent pairs `v = t • u`, so the
division-free condition `⟨R(u,v)v,u⟩ ≤ 0 ∀ u v` is exactly `K ≤ 0` on 2-planes (no extra
constraint from degenerate pairs). -/
theorem curvatureTerm_self (g : SmoothMetric M) (c : OpenPartialHomeomorph M E3)
    (x u w : E3) (t : ℝ) : curvatureTerm g c x u (t • u) w = 0 := by
  funext l
  simp only [curvatureTerm, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have := sum_antisymm_eq_zero (fun i j => t * w k * curvatureCoefficient g c x l k i j)
    (fun i j => by rw [curvatureCoefficient_antisymm g c x l k i j]; ring) u
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem connectionTerm_zero_left (g : SmoothMetric M) (c : OpenPartialHomeomorph M E3)
    (x v : E3) : connectionTerm g c x 0 v = 0 := by
  funext i; simp [connectionTerm]

theorem curvatureTerm_zero_right (g : SmoothMetric M) (c : OpenPartialHomeomorph M E3)
    (x u w : E3) : curvatureTerm g c x u 0 w = 0 := by
  funext l; simp [curvatureTerm]

theorem deriv_comp_const (c : OpenPartialHomeomorph M E3) (p : M) :
    deriv (c ∘ fun _ : ℝ => p) = fun _ => 0 := by
  funext s
  show deriv (fun _ : ℝ => c p) s = 0
  exact deriv_const s _

/-- Non-vacuity of `IsGeodesicOn`: constant curves are geodesics on all of `ℝ`
(the scope document includes constant geodesics). -/
theorem const_isGeodesicOn (g : SmoothMetric M) (p : M) :
    IsGeodesicOn g (fun _ : ℝ => p) univ := by
  refine ⟨contMDiffOn_const, fun c _ s _ _ => ?_⟩
  simp only [alongDerivative, deriv_comp_const, connectionTerm_zero_left, deriv_const', add_zero]

/-- Non-vacuity of `IsJacobiFieldOn` with a nonzero field: along the constant geodesic at `p`,
`J s = s • v` is a Jacobi field on `ℝ`. -/
theorem linear_isJacobiFieldOn (g : SmoothMetric M) (p : M) (v : TangentSpace I3 p) :
    IsJacobiFieldOn g (fun _ : ℝ => p) (fun s => s • v) univ := by
  intro c _
  set w : E3 := mfderiv I3 I3 c p v with hw
  have hfc : fieldCoordinates (fun _ : ℝ => p) (fun s => s • v) c = fun s => s • w := by
    funext s; exact (mfderiv I3 I3 c p).map_smul s v
  refine ⟨?_, fun s _ _ => ?_⟩
  · rw [hfc]; exact (contDiff_id.smul contDiff_const).contDiffOn
  · have h1 : alongDerivative g c (c ∘ fun _ : ℝ => p)
        (fieldCoordinates (fun _ : ℝ => p) (fun s => s • v) c) = fun _ => w := by
      funext r
      have := ((hasDerivAt_id r).smul_const w).deriv
      simp only [id, one_smul] at this
      simp only [alongDerivative, deriv_comp_const, hfc, this]
      exact (add_eq_left).2 (connectionTerm_zero_left g c _ _)
    rw [h1]
    simp only [alongDerivative, deriv_comp_const, deriv_const, zero_add]
    rw [connectionTerm_zero_left, curvatureTerm_zero_right, add_zero]

/-- The field above is not identically zero when `v ≠ 0`, and vanishes only at `s = 0`: the
hypotheses of `NoConjugatePoints` are met by nonzero Jacobi fields, so the clause is not vacuous
in its hypotheses. -/
theorem linear_field_ne_zero (p : M) (v : TangentSpace I3 p) (hv : v ≠ 0) (s : ℝ) (hs : s ≠ 0) :
    (fun s : ℝ => (s • v : TangentSpace I3 p)) s ≠ 0 := by
  simp [hs, hv]

/-- Along a constant geodesic the `NoConjugatePoints` conclusion is tested on the field
`s • v`: it vanishes at `0` and nowhere else, so it is not a counterexample (consistent with
Jacobi fields along constant geodesics being affine). -/
theorem zero_isJacobiFieldOn (g : SmoothMetric M) (p : M) :
    IsJacobiFieldOn g (fun _ : ℝ => p) (fun _ => (0 : TangentSpace I3 p)) univ := by
  simpa using linear_isJacobiFieldOn g p 0

end Audit

/-! ## 2. Reader C: the reading is false (abstract predicates as parameters) -/

theorem closure_C_reading_thm_main_false : ¬ type_of% @ReaderC.reading_thm_main := by
  intro h
  obtain ⟨M, _, _, _, _, _, _, _, _, ⟨g, _, hF⟩, _, _⟩ :=
    h (fun _ _ _ _ => False) (fun _ _ _ _ => False)
  exact hF

/-! ## 3. Model change: the frozen manifold as a manifold modelled on `EuclideanSpace ℝ (Fin 3)` -/

section Transport

open OAI.ThreeManifold

/-- The readers' model space. -/
abbrev EE := EuclideanSpace ℝ (Fin 3)

/-- `Fin 3 → ℝ` (sup norm, the frozen model) `≃L` `EuclideanSpace ℝ (Fin 3)` (the readers'). -/
noncomputable def Lin : E3 ≃L[ℝ] EE := (EuclideanSpace.equiv (Fin 3) ℝ).symm

/-- `Lin` as an open partial homeomorphism. -/
noncomputable def Lh : OpenPartialHomeomorph E3 EE := Lin.toHomeomorph.toOpenPartialHomeomorph

/-- The transported charted space: every chart of the frozen atlas composed with `Lin`. -/
@[reducible] noncomputable def euclCharts (M : Type) [TopologicalSpace M] [ChartedSpace E3 M] :
    ChartedSpace EE M where
  atlas := (fun c => c ≫ₕ Lh) '' atlas E3 M
  chartAt x := chartAt E3 x ≫ₕ Lh
  mem_chart_source x := by simp [Lh]
  chart_mem_atlas x := ⟨_, chart_mem_atlas _ x, rfl⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]

theorem transition_contDiffOn [IsManifold I3 ∞ M] {c d : OpenPartialHomeomorph M E3}
    (hc : c ∈ atlas E3 M) (hd : d ∈ atlas E3 M) :
    ContDiffOn ℝ ∞ (c.symm ≫ₕ d) (c.symm ≫ₕ d).source := by
  have hcd : c.symm ≫ₕ d ∈ contDiffGroupoid ∞ I3 := HasGroupoid.compatible hc hd
  have := (mem_groupoid_of_pregroupoid.mp hcd).1
  simpa [contDiffPregroupoid] using this

theorem Lh_trans_apply (c d : OpenPartialHomeomorph M E3) (z : EE) :
    (d ≫ₕ Lh) ((c ≫ₕ Lh).symm z) = (Lin ∘ (d ∘ c.symm) ∘ Lin.symm) z := rfl

theorem mem_Lh_trans_source (c d : OpenPartialHomeomorph M E3) (y : EE) :
    y ∈ ((c ≫ₕ Lh).symm ≫ₕ (d ≫ₕ Lh)).source ↔
      Lin.symm y ∈ c.target ∧ c.symm (Lin.symm y) ∈ d.source := by
  simp [Lh, Lin, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_target]

/-- The transported structure is a smooth manifold modelled on `𝓡 3`. -/
theorem euclCharts_isManifold [IsManifold I3 ∞ M] :
    @IsManifold ℝ _ EE _ _ EE _ (𝓡 3) ∞ M _ (euclCharts M) := by
  letI := euclCharts M
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
  have h2 : ContDiffOn ℝ ∞ (Lin ∘ (d ∘ c.symm) ∘ Lin.symm)
      (Lin.symm ⁻¹' (c.symm ≫ₕ d).source) :=
    Lin.contDiff.comp_contDiffOn ((transition_contDiffOn hc hd).comp
      Lin.symm.contDiff.contDiffOn (fun x hx => hx))
  refine h2.congr_mono (fun y _ => ?_) (fun y hy => ?_)
  · rfl
  · have hy' : y ∈ ((c ≫ₕ Lh).symm ≫ₕ (d ≫ₕ Lh)).source := by simpa using hy.1
    rw [mem_Lh_trans_source] at hy'
    simpa [OpenPartialHomeomorph.trans_source] using hy'

/-- Orientation transports: the Jacobian determinant of a transported transition map equals that
of the frozen one (conjugation by `Lin`). -/
theorem det_transport (hO : OrientedAtlas (M := M)) {c d : OpenPartialHomeomorph M E3}
    (hc : c ∈ atlas E3 M) (hd : d ∈ atlas E3 M) (y : EE)
    (hy : Lin.symm y ∈ c.target) (hy' : c.symm (Lin.symm y) ∈ d.source) :
    0 < LinearMap.det (fderiv ℝ (fun z => (d ≫ₕ Lh) ((c ≫ₕ Lh).symm z)) y).toLinearMap := by
  have hf : (fun z => (d ≫ₕ Lh) ((c ≫ₕ Lh).symm z)) = (Lin ∘ (d ∘ c.symm)) ∘ Lin.symm := rfl
  rw [hf, Lin.symm.comp_right_fderiv, Lin.comp_fderiv]
  have h := hO c d hc hd _ hy hy'
  rw [← LinearMap.det_conj (fderiv ℝ (d ∘ c.symm) (Lin.symm y)).toLinearMap Lin.toLinearEquiv]
    at h
  exact h

end Transport

/-! ## 4. Orientability and the closed-manifold clauses of the readers, from the frozen ones -/

section Orient

open OAI.ThreeManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]

theorem orient_A (hO : OrientedAtlas (M := M)) :
    letI := euclCharts M; ReaderA.ConjPoints.IsOrientable M := by
  letI := euclCharts M
  haveI := euclCharts_isManifold (M := M)
  refine ⟨atlas EE M, StructureGroupoid.subset_maximalAtlas _, fun x => ⟨chartAt EE x,
    chart_mem_atlas EE x, mem_chart_source EE x⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ y hy hy'
  have h := (mem_Lh_trans_source c d y).1 (by
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨hy, hy'⟩)
  exact det_transport hO hc hd y h.1 h.2

theorem orient_B (hO : OrientedAtlas (M := M)) :
    letI := euclCharts M; haveI := euclCharts_isManifold (M := M);
    ReaderB.Conj.IsOrientable M := by
  letI := euclCharts M
  haveI := euclCharts_isManifold (M := M)
  refine ⟨atlas EE M, fun e he => IsManifold.subset_maximalAtlas he, fun x => ⟨chartAt EE x,
    chart_mem_atlas EE x, mem_chart_source EE x⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ y hy
  have h := (mem_Lh_trans_source c d y).1 hy
  exact det_transport hO hc hd y h.1 h.2

theorem orient_C (hO : OrientedAtlas (M := M)) :
    letI := euclCharts M; ReaderC.IsOrientableSmooth M := by
  letI := euclCharts M
  haveI := euclCharts_isManifold (M := M)
  refine ⟨atlas EE M, fun e he => IsManifold.subset_maximalAtlas he, ?_, ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    exact mem_iUnion₂.2 ⟨chartAt EE x, chart_mem_atlas EE x, mem_chart_source EE x⟩
  · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ y ⟨hy, hy'⟩
    have h := (mem_Lh_trans_source c d y).1 (by
      simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
      exact ⟨hy, hy'⟩)
    rw [fderivWithin_of_isOpen (c ≫ₕ Lh).open_target hy]
    exact det_transport hO hc hd y h.1 h.2

end Orient

/-! ## 5. Named missing bridges (metric, curvature, geodesics, Jacobi fields) and the readings
modulo them -/

section Bridges

open OAI.ThreeManifold

/-- Missing bridge, reader A, forward (frozen ⇒ reader): a frozen smooth metric without conjugate
points yields a coordinate metric of reader A (on the transported atlas) without conjugate points.
Content: `G e y := (metricMatrix g c (Lin.symm y))` conjugated by `Lin` for `e = c ≫ₕ Lh`, the
tensor law from the chain rule, and: a reader-A Jacobi field along a reader-A geodesic (linearized
geodesic equation, `C²`) is a frozen `IsJacobiFieldOn … univ` along a frozen `IsGeodesicOn … univ`
(equivalence of `ξ'' + (DΓ·ξ)(c',c') + 2Γ(c',ξ') = 0` with `D²J + R(J,c')c' = 0` along a
geodesic, and `C²` ⇒ `C^∞` by bootstrapping the ODE with smooth coefficients). -/
def BridgeA_noConj : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    (g : SmoothMetric M), NoConjugatePoints g →
    letI := euclCharts M
    ∃ G : ReaderA.ConjPoints.MetricCoords M,
      ReaderA.ConjPoints.IsSmoothMetric G ∧ ReaderA.ConjPoints.NoConjugatePoints G

/-- Missing bridge, reader A, backward (reader ⇒ frozen): a reader-A coordinate metric of
nonpositive curvature on the transported atlas glues to a `ContMDiffRiemannianMetric` with
`NonpositiveSectionalCurvature`. Content: gluing the tensor-law family into a smooth section of
the hom bundle, and invariance of the coordinate Riemann tensor under `Lin`. -/
def BridgeA_nonpos : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M],
    (letI := euclCharts M
     ∃ G : ReaderA.ConjPoints.MetricCoords M,
      ReaderA.ConjPoints.IsSmoothMetric G ∧ ReaderA.ConjPoints.NonposCurv G) →
    ∃ g : SmoothMetric M, NonpositiveSectionalCurvature g

/-- Missing bridge, reader B, forward: `h.g p v w := g.inner p (Lin.symm v) (Lin.symm w)` is an
`RMetric`, and the variation field of a reader-B geodesic variation is a frozen Jacobi field
along a frozen geodesic on `univ` (differentiate the geodesic equation in the variation
parameter, symmetry of mixed partials, `C^∞` from the joint smoothness of `H`). -/
def BridgeB_noConj : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    (g : SmoothMetric M), NoConjugatePoints g →
    letI := euclCharts M
    haveI := euclCharts_isManifold (M := M)
    ∃ h : ReaderB.Conj.RMetric M, ReaderB.Conj.NoConjugatePoints h

/-- Missing bridge, reader B, backward: a reader-B `RMetric` (pointwise forms, smooth chart
components) with `NonposCurv` is a `ContMDiffRiemannianMetric` (transported by `Lin`) with
`NonpositiveSectionalCurvature` on every chart of the frozen atlas (tensoriality of the coordinate
curvature between `chartAt` charts and arbitrary atlas charts). -/
def BridgeB_nonpos : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M],
    (letI := euclCharts M
     haveI := euclCharts_isManifold (M := M)
     ∃ h : ReaderB.Conj.RMetric M, ReaderB.Conj.NonposCurv h) →
    ∃ g : SmoothMetric M, NonpositiveSectionalCurvature g

theorem closure_A_reading_thm_main (hF : BridgeA_noConj) (hB : BridgeA_nonpos) :
    type_of% @ReaderA.ConjPoints.reading_thm_main := by
  obtain ⟨M, top, _, _, _, _, charts, smooth, hO, ⟨g, hg⟩, hneg⟩ := main_theorem
  letI := euclCharts M
  haveI := euclCharts_isManifold (M := M)
  exact ⟨M, top, euclCharts M, ⟨euclCharts_isManifold, inferInstance, inferInstance,
    inferInstance, inferInstance, orient_A hO⟩, hF M g hg, fun h => hneg (hB M h)⟩

theorem closure_A_reading_abstract_conjpoints (hF : BridgeA_noConj) (hB : BridgeA_nonpos) :
    type_of% @ReaderA.ConjPoints.reading_abstract_conjpoints :=
  closure_A_reading_thm_main hF hB

theorem closure_B_reading_thm_main (hF : BridgeB_noConj) (hB : BridgeB_nonpos) :
    type_of% @ReaderB.Conj.reading_thm_main := by
  obtain ⟨M, top, _, _, _, _, charts, smooth, hO, ⟨g, hg⟩, hneg⟩ := main_theorem
  letI := euclCharts M
  haveI := euclCharts_isManifold (M := M)
  exact ⟨M, top, euclCharts M, euclCharts_isManifold, inferInstance, inferInstance,
    inferInstance, inferInstance, orient_B hO, hF M g hg, fun h => hneg (hB M h)⟩

theorem closure_B_reading_abstract (hF : BridgeB_noConj) (hB : BridgeB_nonpos) :
    type_of% @ReaderB.Conj.reading_abstract := by
  obtain ⟨M, t, c, hm, h1, h2, h3, h4, h5, h6, h7⟩ := closure_B_reading_thm_main hF hB
  exact ⟨M, t, c, hm, h1, h2, h3, h4, h5, h6, fun h hh => h7 ⟨h, hh⟩⟩

end Bridges

end ConjPointsClosure

#print axioms ConjPointsClosure.curvatureCoefficient_antisymm
#print axioms ConjPointsClosure.curvatureTerm_self
#print axioms ConjPointsClosure.const_isGeodesicOn
#print axioms ConjPointsClosure.linear_isJacobiFieldOn
#print axioms ConjPointsClosure.linear_field_ne_zero
#print axioms ConjPointsClosure.zero_isJacobiFieldOn
#print axioms ConjPointsClosure.closure_C_reading_thm_main_false
#print axioms ConjPointsClosure.euclCharts_isManifold
#print axioms ConjPointsClosure.orient_A
#print axioms ConjPointsClosure.orient_B
#print axioms ConjPointsClosure.orient_C
#print axioms ConjPointsClosure.closure_A_reading_thm_main
#print axioms ConjPointsClosure.closure_A_reading_abstract_conjpoints
#print axioms ConjPointsClosure.closure_B_reading_thm_main
#print axioms ConjPointsClosure.closure_B_reading_abstract
