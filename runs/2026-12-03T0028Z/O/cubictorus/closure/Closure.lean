import Readings.cubictorus
import ComparatorChallenges.CubicTorus


/-!
# Closure of the `cubictorus` readings (target O, run 2026-12-03T0028Z) against `OAI.CubicTorus`

Frozen theorem used: `OAI.CubicTorus.unit_cubic_isoperimetric` (only by name).

## Bridges proved here (all as equalities, not one-sided bounds)
* Frozen side: a measurable minimizer exists at every `V ∈ (0,1)` (null-measurable minimizer
  + measurable a.e.-version + the frozen iff, `exists_measurable_minimizer`); every finite-perimeter
  set of volume `V` has perimeter `≥ I(V)` (`profile_le`); `IsMinimizerAt V E ↔ IsMinimizerAt (1-V) Eᶜ`
  for `V > 1/2` (`minimizer_compl`, from the iff and the definition of `StandardRegionAt`).
* The quotient map `quotientMap : ℝ³ → PiLp 2 (AddCircle 1)` has a measurable section with values in
  the fundamental cube (`sec`, from `AddCircle.measurableEquivIco`); hence for a measurable saturated
  `L ⊆ ℝ³`, `quotientMap '' L` is measurable, its frozen volume is `vol (L ∩ cube)` and its frozen
  perimeter is the sup over admissible fields of `∫_{cube ∩ L} div F`.
* Reader A (`E3 ⧸ lattice`): `S ↦ quotientMap '' lift S`; admissible fields coincide (`admA_iff`),
  divergences coincide on differentiable fields (`divA_eq`), `perA_eq`, `bridgeA`.
* Reader B (periodic subsets of `E3`): `lat = latticeVector` (`lat_eq`), test fields = admissible
  fields (`testField_iff`), `divg` is the frozen divergence verbatim, `bridgeB`.
* Reader C (periodic subsets of `Fin 3 → ℝ`): transport of fields `fieldEquiv`, `admC_iff`
  (smoothness via `PiLp.continuousLinearEquiv`, `∑ φᵢ² ≤ 1 ↔ ‖F‖ ≤ 1`), chain rule `divC_eq`,
  change of variables by the measure-preserving `WithLp.ofLp`, `bridgeC`.
* Generic transfer (`Bridge.isLeast`, `Bridge.rmin_iff`, `Bridge.rmin_compl`): in each reader's model
  "minimizer among the reader's sets" ↔ "the image is a frozen minimizer" (the reader quantifies over
  measurable sets, the frozen statement over null-measurable ones; the bridge shows this is harmless).

## Links (reader theorem → status)
* `ReaderA.reading_profile` → (a) closed, `closure_A_reading_profile`.
* `ReaderA.reading_profile_iInf` → (a) closed, `closure_A_reading_profile_iInf`.
* `ReaderA.reading_complements` → (a) closed, `closure_A_reading_complements`.
* `ReaderB.readingProfile` → (a) closed, `closure_B_readingProfile`.
* `ReaderB.readingComplement` → (a) closed, `closure_B_readingComplement`.
* `ReaderC.reading_profile` → (a) closed, `closure_C_reading_profile`.
* (c) open, missing bridges `TorusIsometryLift` and `RegionBridge` below (stated as named Props,
  not proved, and the readings are NOT proved modulo them in this run):
  `ReaderA.reading_classification`, `ReaderA.reading_listed_are_minimizers`,
  `ReaderA.reading_both_types_at_endpoints`, `ReaderA.reading_no_further_equality_cases`,
  `ReaderB.readingClassification`, `ReaderB.readingListedAreMinimizers`, `ReaderB.readingEndpoints`,
  `ReaderB.readingComplementClassification`, `ReaderC.reading_classification`,
  `ReaderC.reading_both_types_endpoints`, `ReaderC.reading_no_further_equality`,
  `ReaderC.reading_complements`.
  The frozen equality class is "a.e.-congruent under an isometry of the metric space
  `PiLp 2 (AddCircle 1)`" to a canonical centred region; the readers use Euclidean isometries of `ℝ³`
  preserving lattice cosets (A, B) or signed permutations plus translations (C), and their own
  placed regions. Missing: (1) every isometry of the frozen torus lifts to such a Euclidean isometry
  (covering-space lifting + Mazur–Ulam; Mathlib has no lifting of isometries through
  `ℝ³ → PiLp 2 (AddCircle 1)`), and conversely such Euclidean maps descend to isometries of
  `PiLp 2 (AddCircle 1)` (needs `dist (q x) (q y) = min_n ‖x - y - n‖`, from `AddCircle.norm_eq`);
  (2) the reader regions are the images (up to a torus translation, for B's slab
  `{fract x₀ < V}` versus the centred frozen slab) of the canonical frozen regions.
* `ReaderB.readingNoFurther` → (c) open: besides the two bridges it needs the geometric fact that
  off the transition volumes a ball, a tube and a slab of the same volume are not a.e.-congruent
  (e.g. via perimeter values `2√(πV) ≠ (36π)^{1/3}V^{2/3}`, or translation invariance of tubes and
  slabs). The frozen statement does not assert it; it is implicit in the scope document's
  "exactly balls, tubes, slabs ... in the appropriate volume ranges" (disclosed).

## Scope classification
Every reading states a claim listed in scope document 354 (profile, existence, classification with
transition equality cases, complements): all disclosed; no undisclosed reading.

## Degeneracy check
No reader definition is degenerate: on measurable periodic sets each reader's perimeter equals the
frozen perimeter (`perA_eq`, `bridgeB.per_eq`, `perC_eq`) and each volume equals the frozen volume, so
the closures above are equivalences of the models, not consequences of a weak reading.
-/

open MeasureTheory Set
open scoped ENNReal

namespace CubicClosure
open OAI.CubicTorus

noncomputable section

/-! ## Consequences of the frozen theorem -/

theorem small_congr_ae {W : ℝ} {A B : Set Torus} (hAB : A =ᵐ[torusVolume] B)
    (hA : SmallStandardRegion W A) : SmallStandardRegion W B := by
  unfold SmallStandardRegion CongruentAE at *
  rcases hA with ⟨h1, φ, hφ⟩ | ⟨h1, h2, φ, hφ⟩ | ⟨h1, φ, hφ⟩
  · exact Or.inl ⟨h1, φ, hAB.symm.trans hφ⟩
  · exact Or.inr (Or.inl ⟨h1, h2, φ, hAB.symm.trans hφ⟩)
  · exact Or.inr (Or.inr ⟨h1, φ, hAB.symm.trans hφ⟩)

theorem standard_congr_ae {V : ℝ} {E F : Set Torus} (h : E =ᵐ[torusVolume] F)
    (hE : StandardRegionAt V E) : StandardRegionAt V F := by
  unfold StandardRegionAt at *
  split_ifs at hE ⊢
  · exact small_congr_ae h hE
  · exact small_congr_ae (Filter.EventuallyEq.compl h) hE

theorem exists_measurable_minimizer {V : ℝ} (hV : V ∈ Ioo (0 : ℝ) 1) :
    ∃ M : Set Torus, MeasurableSet M ∧ IsMinimizerAt V M := by
  obtain ⟨⟨E, hE⟩, -, hiff⟩ := unit_cubic_isoperimetric V hV
  obtain ⟨t, -, ht, hte⟩ := hE.1.1.exists_measurable_superset_ae_eq
  exact ⟨t, ht, (hiff t).2 (standard_congr_ae hte.symm ((hiff E).1 hE))⟩

theorem profile_le {V : ℝ} (hV : V ∈ Ioo (0 : ℝ) 1) {F : Set Torus} (hF : FinitePerimeter F)
    (hv : torusVolume F = ENNReal.ofReal V) :
    ENNReal.ofReal (candidateProfile V) ≤ perimeter F := by
  obtain ⟨⟨E, hE⟩, hper, -⟩ := unit_cubic_isoperimetric V hV
  rw [← hper E hE]; exact hE.2.2 F hF hv

theorem minimizer_compl {V : ℝ} (hV : V ∈ Ioo (1 / 2 : ℝ) 1) (E : Set Torus) :
    IsMinimizerAt V E ↔ IsMinimizerAt (1 - V) Eᶜ := by
  have hV' : V ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hV.1], hV.2⟩
  have hW : 1 - V ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hV.2], by linarith [hV.1]⟩
  rw [(unit_cubic_isoperimetric V hV').2.2, (unit_cubic_isoperimetric (1 - V) hW).2.2]
  unfold StandardRegionAt
  rw [if_neg (by linarith [hV.1]), if_pos (by linarith [hV.1])]

/-! ## A generic bridge from a reader's model to the frozen torus -/

structure Bridge {X : Type*} (Good : X → Prop) (per vol : X → ℝ≥0∞) (img : X → Set Torus) :
    Prop where
  meas : ∀ x, Good x → MeasurableSet (img x)
  per_eq : ∀ x, Good x → per x = perimeter (img x)
  vol_eq : ∀ x, Good x → vol x = torusVolume (img x)
  surj : ∀ M, MeasurableSet M → ∃ x, Good x ∧ img x = M

/-- The reader-side minimizer predicate, in normal form. -/
def RMin {X : Type*} (Good : X → Prop) (per vol : X → ℝ≥0∞) (V : ℝ) (x : X) : Prop :=
  Good x ∧ per x < ⊤ ∧ vol x = ENNReal.ofReal V ∧
    ∀ y, Good y → per y < ⊤ → vol y = ENNReal.ofReal V → per x ≤ per y

section
variable {X : Type*} {Good : X → Prop} {per vol : X → ℝ≥0∞} {img : X → Set Torus}

theorem Bridge.isLeast (hB : Bridge Good per vol img) {V : ℝ} (hV : V ∈ Ioo (0 : ℝ) 1) :
    IsLeast {p | ∃ x, Good x ∧ per x < ⊤ ∧ vol x = ENNReal.ofReal V ∧ per x = p}
      (ENNReal.ofReal (candidateProfile V)) := by
  constructor
  · obtain ⟨M, hM, hmin⟩ := exists_measurable_minimizer hV
    obtain ⟨x, hx, rfl⟩ := hB.surj M hM
    have hp := (unit_cubic_isoperimetric V hV).2.1 _ hmin
    refine ⟨x, hx, ?_, ?_, ?_⟩
    · rw [hB.per_eq x hx, hp]; exact ENNReal.ofReal_lt_top
    · rw [hB.vol_eq x hx]; exact hmin.2.1
    · rw [hB.per_eq x hx, hp]
  · rintro p ⟨x, hx, hlt, hv, rfl⟩
    rw [hB.per_eq x hx]
    exact profile_le hV ⟨(hB.meas x hx).nullMeasurableSet, by rwa [← hB.per_eq x hx]⟩
      (by rw [← hB.vol_eq x hx, hv])

theorem Bridge.rmin_iff (hB : Bridge Good per vol img) {V : ℝ} (hV : V ∈ Ioo (0 : ℝ) 1) {x : X}
    (hx : Good x) : RMin Good per vol V x ↔ IsMinimizerAt V (img x) := by
  constructor
  · rintro ⟨-, hlt, hv, hle⟩
    refine ⟨⟨(hB.meas x hx).nullMeasurableSet, by rwa [← hB.per_eq x hx]⟩,
      by rw [← hB.vol_eq x hx, hv], ?_⟩
    intro F hF hFv
    obtain ⟨M, hM, hmin⟩ := exists_measurable_minimizer hV
    obtain ⟨y, hy, rfl⟩ := hB.surj M hM
    have hp := (unit_cubic_isoperimetric V hV).2.1 _ hmin
    rw [← hB.per_eq x hx]
    calc per x ≤ per y := hle y hy (by rw [hB.per_eq y hy, hp]; exact ENNReal.ofReal_lt_top)
            (by rw [hB.vol_eq y hy]; exact hmin.2.1)
      _ = ENNReal.ofReal (candidateProfile V) := by rw [hB.per_eq y hy, hp]
      _ ≤ perimeter F := profile_le hV hF hFv
  · rintro ⟨⟨-, hlt⟩, hv, hle⟩
    refine ⟨hx, by rwa [hB.per_eq x hx], by rw [hB.vol_eq x hx, hv], ?_⟩
    intro y hy _ hyv
    rw [hB.per_eq x hx, hB.per_eq y hy]
    exact hle _ ⟨(hB.meas y hy).nullMeasurableSet, by rwa [← hB.per_eq y hy]⟩
      (by rw [← hB.vol_eq y hy, hyv])

theorem Bridge.rmin_compl (hB : Bridge Good per vol img) (c : X → X)
    (hc : ∀ x, Good (c x) ↔ Good x) (himg : ∀ x, Good x → img (c x) = (img x)ᶜ)
    {V : ℝ} (hV : V ∈ Ioo (1 / 2 : ℝ) 1) (x : X) :
    RMin Good per vol V x ↔ RMin Good per vol (1 - V) (c x) := by
  have hV' : V ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hV.1], hV.2⟩
  have hW : 1 - V ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hV.2], by linarith [hV.1]⟩
  by_cases hx : Good x
  · rw [hB.rmin_iff hV' hx, hB.rmin_iff hW ((hc x).2 hx), himg x hx]
    exact minimizer_compl hV _
  · exact ⟨fun h => absurd h.1 hx, fun h => absurd ((hc x).1 h.1) hx⟩

end

/-! ## The quotient map of the frozen statement -/

instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

theorem coe_eq_iff (a b : ℝ) : ((a : AddCircle (1 : ℝ)) = b) ↔ ∃ n : ℤ, a - b = n := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one]
  exact exists_congr fun n => eq_comm

theorem q_eq_iff (x y : Cover) :
    quotientMap x = quotientMap y ↔ ∀ i, ∃ n : ℤ, x i - y i = n := by
  constructor
  · intro h i
    have := congrArg (fun t : Torus => t i) h
    exact (coe_eq_iff _ _).1 this
  · intro h
    unfold quotientMap
    congr 1
    funext i
    exact (coe_eq_iff _ _).2 (h i)

theorem q_add_lattice (x : Cover) (n : Fin 3 → ℤ) :
    quotientMap (x + latticeVector n) = quotientMap x := by
  rw [q_eq_iff]
  intro i
  exact ⟨n i, by simp [latticeVector]⟩

theorem measurable_q : Measurable quotientMap := by
  have : Continuous quotientMap := by
    unfold quotientMap
    fun_prop
  exact this.measurable

/-- A measurable section of the quotient map, with values in the fundamental cube. -/
def sec (t : Torus) : Cover := WithLp.toLp 2 (fun i => ((AddCircle.equivIco (1 : ℝ) 0 (t i)) : ℝ))

theorem q_sec (t : Torus) : quotientMap (sec t) = t := by
  unfold quotientMap sec
  congr 1
  funext i
  exact (AddCircle.equivIco (1 : ℝ) 0).left_inv _

theorem q_surj : Function.Surjective quotientMap := fun t => ⟨sec t, q_sec t⟩

theorem measurable_sec : Measurable sec := by
  have hc : ∀ i : Fin 3, Measurable (fun t : Torus => t i) := fun i =>
    (by fun_prop : Continuous fun t : Torus => t i).measurable
  have h1 : Measurable (fun t : Torus => fun i : Fin 3 =>
      ((AddCircle.equivIco (1 : ℝ) 0 (t i)) : ℝ)) := by
    refine measurable_pi_iff.mpr (fun i => ?_)
    exact measurable_subtype_coe.comp ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp (hc i))
  have h2 : Continuous (WithLp.toLp 2 : (Fin 3 → ℝ) → Cover) := by fun_prop
  exact h2.measurable.comp h1

/-- Saturated subsets of the cover (unions of fibres of the quotient map). -/
def Saturated (L : Set Cover) : Prop :=
  ∀ x y, quotientMap x = quotientMap y → x ∈ L → y ∈ L

theorem preimage_image_q {L : Set Cover} (hL : Saturated L) :
    quotientMap ⁻¹' (quotientMap '' L) = L := by
  ext y; constructor
  · rintro ⟨x, hx, hxy⟩; exact hL x y hxy hx
  · intro hy; exact ⟨y, hy, rfl⟩

theorem image_q_eq {L : Set Cover} (hL : Saturated L) : quotientMap '' L = sec ⁻¹' L := by
  ext t; constructor
  · rintro ⟨x, hx, rfl⟩; exact hL x _ (q_sec _).symm hx
  · intro ht; exact ⟨sec t, ht, q_sec t⟩

theorem saturated_compl {L : Set Cover} (hL : Saturated L) : Saturated Lᶜ :=
  fun x y h hx hy => hx (hL y x h.symm hy)

theorem image_q_compl {L : Set Cover} (hL : Saturated L) :
    quotientMap '' Lᶜ = (quotientMap '' L)ᶜ := by
  rw [image_q_eq hL, image_q_eq (saturated_compl hL)]; rfl

theorem measurableSet_image_q {L : Set Cover} (hLm : MeasurableSet L) (hL : Saturated L) :
    MeasurableSet (quotientMap '' L) := by
  rw [image_q_eq hL]; exact measurable_sec hLm

theorem vol_image_q {L : Set Cover} (hLm : MeasurableSet L) (hL : Saturated L) :
    torusVolume (quotientMap '' L) = volume (L ∩ fundamentalCube) := by
  unfold torusVolume
  rw [Measure.map_apply measurable_q (measurableSet_image_q hLm hL), preimage_image_q hL,
    Measure.restrict_apply hLm]

theorem per_image_q {L : Set Cover} (hL : Saturated L) :
    perimeter (quotientMap '' L) = ⨆ (F : Cover → Cover) (_ : AdmissibleField F),
      ENNReal.ofReal (∫ x in fundamentalCube ∩ L, divergence F x) := by
  unfold perimeter; rw [preimage_image_q hL]

theorem saturated_preimage (M : Set Torus) : Saturated (quotientMap ⁻¹' M) :=
  fun x y h hx => by simpa [mem_preimage, h] using hx

theorem differentiable_of_adm {F : Cover → Cover} (hF : AdmissibleField F) : Differentiable ℝ F :=
  hF.1.differentiable (by simp)

/-! ## Profile of the readers -/

theorem profile_eq_A (V : ℝ) : ReaderA.profile V = candidateProfile V := by
  unfold ReaderA.profile candidateProfile; simp only [min_assoc]

theorem profile_eq_B (V : ℝ) : ReaderB.prof V = candidateProfile V := by
  unfold ReaderB.prof candidateProfile; simp only [min_assoc]

theorem profile_eq_C (V : ℝ) : ReaderC.profile V = candidateProfile V := by
  unfold ReaderC.profile candidateProfile; rfl

/-! ## Reader A: the quotient group `E3 ⧸ lattice` -/

theorem projA_eq_of {x y : Cover} (h : quotientMap x = quotientMap y) :
    ReaderA.proj x = ReaderA.proj y := by
  rw [q_eq_iff] at h
  unfold ReaderA.proj
  rw [QuotientAddGroup.eq]
  show ∀ i, ∃ n : ℤ, (-x + y) i = n
  intro i
  obtain ⟨n, hn⟩ := h i
  exact ⟨-n, by simp; linarith⟩

theorem q_eq_of_projA {x y : Cover} (h : ReaderA.proj x = ReaderA.proj y) :
    quotientMap x = quotientMap y := by
  unfold ReaderA.proj at h
  rw [QuotientAddGroup.eq] at h
  have h' : ∀ i, ∃ n : ℤ, (-x + y) i = n := h
  rw [q_eq_iff]; intro i
  obtain ⟨n, hn⟩ := h' i
  exact ⟨-n, by simp at hn; push_cast; linarith⟩

theorem saturated_liftA (S : Set ReaderA.Torus) : Saturated (ReaderA.lift S) :=
  fun x y h hx => by
    show ReaderA.proj y ∈ S
    rw [← projA_eq_of h]; exact hx

theorem admA_iff (φ : Cover → Cover) : ReaderA.AdmissibleField φ ↔ AdmissibleField φ := by
  unfold ReaderA.AdmissibleField AdmissibleField
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  constructor
  · intro h n x; exact h x _ (fun i => ⟨n i, rfl⟩)
  · intro h x m hm
    have hm' : ∀ i, ∃ k : ℤ, m i = k := hm
    choose k hk using hm'
    have : m = latticeVector k := by
      ext i; simp [latticeVector, hk]
    rw [this]; exact h k x

theorem divA_eq {φ : Cover → Cover} (hφ : Differentiable ℝ φ) (x : Cover) :
    ReaderA.divergence φ x = divergence φ x := by
  unfold ReaderA.divergence divergence
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have : (fun y => φ y i) = (EuclideanSpace.proj i : Cover →L[ℝ] ℝ) ∘ φ := rfl
  rw [this, fderiv_comp x (EuclideanSpace.proj i).differentiableAt (hφ x),
    ContinuousLinearMap.fderiv]
  rfl

theorem perA_eq (S : Set ReaderA.Torus) (hm : MeasurableSet (ReaderA.lift S)) :
    ReaderA.perimeter S = perimeter (quotientMap '' ReaderA.lift S) := by
  rw [per_image_q (saturated_liftA S)]
  unfold ReaderA.perimeter
  refine iSup_congr fun φ => iSup_congr_Prop (admA_iff φ) fun hφ => ?_
  have hd := differentiable_of_adm hφ
  have : (fun x => (ReaderA.lift S).indicator (fun _ => (1 : ℝ)) x * ReaderA.divergence φ x)
      = (ReaderA.lift S).indicator (divergence φ) := by
    ext x; by_cases hx : x ∈ ReaderA.lift S <;> simp [hx, divA_eq hd x]
  rw [this, setIntegral_indicator hm]
  rfl

theorem bridgeA : Bridge (fun S : Set ReaderA.Torus => MeasurableSet (ReaderA.lift S))
    ReaderA.perimeter ReaderA.torusVol (fun S => quotientMap '' ReaderA.lift S) where
  meas S hS := measurableSet_image_q hS (saturated_liftA S)
  per_eq S hS := perA_eq S hS
  vol_eq S hS := (vol_image_q hS (saturated_liftA S)).symm
  surj M hM := by
    have hl : ReaderA.lift (ReaderA.proj '' (quotientMap ⁻¹' M)) = quotientMap ⁻¹' M := by
      ext x; constructor
      · rintro ⟨y, hy, hyx⟩
        show quotientMap x ∈ M
        rw [← q_eq_of_projA hyx]; exact hy
      · intro hx; exact ⟨x, hx, rfl⟩
    refine ⟨ReaderA.proj '' (quotientMap ⁻¹' M), ?_, ?_⟩
    · rw [hl]; exact measurable_q hM
    · rw [hl]; exact image_preimage_eq M q_surj

theorem isMinA_iff (V : ℝ) (S : Set ReaderA.Torus) :
    ReaderA.IsMinimizer V S ↔ RMin (fun S : Set ReaderA.Torus => MeasurableSet (ReaderA.lift S))
      ReaderA.perimeter ReaderA.torusVol V S := by
  unfold ReaderA.IsMinimizer RMin ReaderA.FinitePerimeter
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, h2, h3, fun y hy hy2 hy3 => h4 y ⟨hy, hy2⟩ hy3⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2⟩, h3, fun y hy hy3 => h4 y hy.1 hy.2 hy3⟩

theorem closure_A_reading_profile : type_of% @ReaderA.reading_profile := by
  intro V hV
  rw [profile_eq_A]
  convert bridgeA.isLeast hV using 2
  simp only [ReaderA.FinitePerimeter, and_assoc]

theorem closure_A_reading_profile_iInf : type_of% @ReaderA.reading_profile_iInf := by
  intro V hV
  have h := closure_A_reading_profile V hV
  obtain ⟨S, hS, hv, hp⟩ := h.1
  refine ⟨le_antisymm ((iInf₂_le S ⟨hS, hv⟩).trans_eq hp) (le_iInf₂ fun T hT => ?_), S, hS, hv, hp⟩
  exact h.2 ⟨T, hT.1, hT.2, rfl⟩

theorem closure_A_reading_complements : type_of% @ReaderA.reading_complements := by
  intro V hV
  have hc := bridgeA.rmin_compl compl
    (fun S => by simp only [ReaderA.lift, preimage_compl, MeasurableSet.compl_iff])
    (fun S _ => by
      show quotientMap '' ReaderA.lift Sᶜ = _
      rw [← image_q_compl (saturated_liftA S)]; rfl) hV
  ext S
  simp only [mem_setOf_eq, mem_image]
  constructor
  · intro h
    refine ⟨Sᶜ, ?_, compl_compl S⟩
    exact (isMinA_iff _ _).2 ((hc S).1 ((isMinA_iff _ _).1 h))
  · rintro ⟨T, hT, rfl⟩
    refine (isMinA_iff _ _).2 ((hc Tᶜ).2 ?_)
    rw [compl_compl]; exact (isMinA_iff _ _).1 hT

/-! ## Reader B: periodic subsets of `E3` -/

theorem lat_eq (z : Fin 3 → ℤ) : ReaderB.lat z = latticeVector z := by
  ext i; simp [ReaderB.lat, latticeVector, Pi.single_apply]

theorem isPer_ind_iff (E : Set Cover) : ReaderB.IsPer (E.indicator (1 : Cover → ℝ)) ↔
    ∀ (z : Fin 3 → ℤ) (x : Cover), (x + latticeVector z ∈ E ↔ x ∈ E) := by
  unfold ReaderB.IsPer
  refine forall_congr' fun z => forall_congr' fun x => ?_
  rw [lat_eq]
  by_cases h1 : x + latticeVector z ∈ E <;> by_cases h2 : x ∈ E <;>
    simp [h1, h2]

/-- Good sets of reader B: measurable and periodic. -/
def GoodB (E : Set Cover) : Prop := MeasurableSet E ∧ ReaderB.IsPer (E.indicator (1 : Cover → ℝ))

theorem saturated_of_goodB {E : Set Cover} (hE : GoodB E) : Saturated E := by
  intro x y h hx
  rw [q_eq_iff] at h
  choose n hn using h
  have hy : y = x + latticeVector (fun i => -n i) := by
    ext i; simp [latticeVector]; linarith [hn i]
  rw [hy]; exact ((isPer_ind_iff E).1 hE.2 _ x).2 hx

theorem goodB_compl (E : Set Cover) : GoodB Eᶜ ↔ GoodB E := by
  unfold GoodB
  rw [isPer_ind_iff, isPer_ind_iff, MeasurableSet.compl_iff]
  refine and_congr Iff.rfl (forall_congr' fun z => forall_congr' fun x => ?_)
  simp only [mem_compl_iff, not_iff_not]

theorem testField_iff (φ : Cover → Cover) : ReaderB.IsTestField φ ↔ AdmissibleField φ := by
  unfold ReaderB.IsTestField AdmissibleField ReaderB.IsPer
  simp only [lat_eq]
  try exact and_congr Iff.rfl (and_congr ⟨fun h n x => h n x, fun h n x => h n x⟩ Iff.rfl)

theorem bridgeB : Bridge GoodB ReaderB.per ReaderB.vol (fun E => quotientMap '' E) where
  meas E hE := measurableSet_image_q hE.1 (saturated_of_goodB hE)
  per_eq E hE := by
    rw [per_image_q (saturated_of_goodB hE)]
    unfold ReaderB.per
    refine iSup_congr fun φ => iSup_congr_Prop (testField_iff φ) fun hφ => ?_
    rw [setIntegral_indicator hE.1]
    rfl
  vol_eq E hE := (vol_image_q hE.1 (saturated_of_goodB hE)).symm
  surj M hM := by
    refine ⟨quotientMap ⁻¹' M, ⟨measurable_q hM, ?_⟩, image_preimage_eq M q_surj⟩
    rw [isPer_ind_iff]
    intro z x
    simp only [mem_preimage, q_add_lattice]

theorem isMinB_iff (V : ℝ) (E : Set Cover) :
    ReaderB.IsMin V E ↔ RMin GoodB ReaderB.per ReaderB.vol V E := by
  unfold ReaderB.IsMin ReaderB.Adm RMin GoodB
  simp only [← lt_top_iff_ne_top]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
    exact ⟨⟨h1, h2⟩, h3, h4, fun y hy hy2 hy3 => h5 y ⟨hy.1, hy.2, hy2, hy3⟩⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
    exact ⟨⟨h1, h2, h3, h4⟩, fun y hy => h5 y ⟨hy.1, hy.2.1⟩ hy.2.2.1 hy.2.2.2⟩

theorem closure_B_readingProfile : type_of% @ReaderB.readingProfile := by
  intro V hV
  rw [profile_eq_B]
  convert bridgeB.isLeast hV using 2
  simp only [ReaderB.Adm, GoodB, lt_top_iff_ne_top, and_assoc]

theorem closure_B_readingComplement : type_of% @ReaderB.readingComplement := by
  intro V hV E
  rw [isMinB_iff, isMinB_iff]
  exact bridgeB.rmin_compl compl goodB_compl
    (fun E hE => image_q_compl (saturated_of_goodB hE)) hV E

/-! ## Reader C: periodic subsets of `Fin 3 → ℝ` -/

/-- The lift of a reader-C set to the Euclidean cover. -/
def liftC (E : Set (Fin 3 → ℝ)) : Set Cover := WithLp.ofLp ⁻¹' E

def GoodC (E : Set (Fin 3 → ℝ)) : Prop := MeasurableSet E ∧ ReaderC.IsZ3Periodic E

theorem continuous_ofLp' : Continuous (WithLp.ofLp : Cover → (Fin 3 → ℝ)) := by fun_prop

theorem saturated_liftC {E : Set (Fin 3 → ℝ)} (hE : ReaderC.IsZ3Periodic E) :
    Saturated (liftC E) := by
  intro x y h hx
  rw [q_eq_iff] at h
  choose n hn using h
  have hy : WithLp.ofLp y = WithLp.ofLp x + fun i => ((-n i : ℤ) : ℝ) := by
    funext i; simp; linarith [hn i]
  show WithLp.ofLp y ∈ E
  rw [hy]; exact (hE _ _).1 hx

theorem cube_eq_preimage : fundamentalCube = WithLp.ofLp ⁻¹' ReaderC.fund := by
  ext x; simp [fundamentalCube, ReaderC.fund]

theorem toLp_single (i : Fin 3) :
    WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin 3 → ℝ) = EuclideanSpace.single i (1 : ℝ) := by
  first
  | rfl
  | (ext j; simp [Pi.single_apply])

/-- Transport of vector fields between the two models. -/
def fieldEquiv : (Cover → Cover) ≃ ((Fin 3 → ℝ) → (Fin 3 → ℝ)) where
  toFun F := fun x => WithLp.ofLp (F (WithLp.toLp 2 x))
  invFun φ := fun y => WithLp.toLp 2 (φ (WithLp.ofLp y))
  left_inv _ := rfl
  right_inv _ := rfl

theorem divC_eq {F : Cover → Cover} (hF : Differentiable ℝ F) (y : Cover) :
    ReaderC.divergence (fieldEquiv F) (WithLp.ofLp y) = divergence F y := by
  unfold ReaderC.divergence divergence
  refine Finset.sum_congr rfl (fun i _ => ?_)
  let A : (Fin 3 → ℝ) →L[ℝ] Cover :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap
  have hA : ∀ z, A z = WithLp.toLp 2 z := fun z => rfl
  have hfun : (fun z => fieldEquiv F z i) = (EuclideanSpace.proj i : Cover →L[ℝ] ℝ) ∘ F ∘ A := rfl
  have hd : HasFDerivAt (fun z => fieldEquiv F z i)
      ((EuclideanSpace.proj i : Cover →L[ℝ] ℝ).comp ((fderiv ℝ F y).comp A)) (WithLp.ofLp y) := by
    rw [hfun]
    refine (EuclideanSpace.proj i : Cover →L[ℝ] ℝ).hasFDerivAt.comp _ ?_
    have : A (WithLp.ofLp y) = y := rfl
    refine HasFDerivAt.comp _ ?_ A.hasFDerivAt
    rw [this]; exact (hF y).hasFDerivAt
  rw [hd.fderiv]
  show (fderiv ℝ F y (A (Pi.single i 1))) i = _
  rw [hA, toLp_single]

theorem admC_iff (F : Cover → Cover) : ReaderC.AdmissibleField (fieldEquiv F) ↔ AdmissibleField F := by
  unfold ReaderC.AdmissibleField AdmissibleField
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fieldEquiv F) ↔
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F := by
    have : fieldEquiv F = L ∘ F ∘ L.symm := rfl
    rw [this, L.comp_contDiff_iff, L.symm.contDiff_comp_iff]
  refine and_congr hcd (and_congr ?_ ?_)
  · constructor
    · intro h n y
      have := h (WithLp.ofLp y) n
      apply WithLp.ofLp_injective
      exact this
    · intro h x n
      show WithLp.ofLp (F (WithLp.toLp 2 (x + fun i => (n i : ℝ)))) = WithLp.ofLp (F (WithLp.toLp 2 x))
      have := h n (WithLp.toLp 2 x)
      rw [← this]; rfl
  · constructor
    · intro h y
      have := h (WithLp.ofLp y)
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
      simpa [fieldEquiv, Real.norm_eq_abs, sq_abs] using this
    · intro h x
      have := h (WithLp.toLp 2 x)
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_one] at this
      simpa [fieldEquiv, Real.norm_eq_abs, sq_abs] using this

theorem perC_eq (E : Set (Fin 3 → ℝ)) (hE : GoodC E) :
    ReaderC.perimeter E = perimeter (quotientMap '' liftC E) := by
  rw [per_image_q (saturated_liftC hE.2)]
  unfold ReaderC.perimeter
  rw [if_pos hE.1, ← fieldEquiv.iSup_comp]
  refine iSup_congr fun F => iSup_congr_Prop (admC_iff F) fun hF => ?_
  have hd := differentiable_of_adm hF
  have h1 : (fun x => E.indicator (fun _ => (1 : ℝ)) x * ReaderC.divergence (fieldEquiv F) x)
      = E.indicator (ReaderC.divergence (fieldEquiv F)) := by
    ext x; by_cases hx : x ∈ E <;> simp [hx]
  rw [h1, setIntegral_indicator hE.1]
  have hpres := PiLp.volume_preserving_ofLp (Fin 3)
  have hemb : MeasurableEmbedding (WithLp.ofLp : Cover → (Fin 3 → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
  rw [← hpres.setIntegral_preimage_emb hemb]
  congr 2
  · rw [cube_eq_preimage]; rfl
  · funext y; exact divC_eq hd y

theorem bridgeC : Bridge GoodC ReaderC.perimeter ReaderC.torusVol
    (fun E => quotientMap '' liftC E) where
  meas E hE := measurableSet_image_q (continuous_ofLp'.measurable hE.1) (saturated_liftC hE.2)
  per_eq E hE := perC_eq E hE
  vol_eq E hE := by
    rw [vol_image_q (L := liftC E) (continuous_ofLp'.measurable hE.1) (saturated_liftC hE.2), cube_eq_preimage]
    unfold ReaderC.torusVol liftC
    have hf : MeasurableSet ReaderC.fund := MeasurableSet.univ_pi fun _ => measurableSet_Ico
    rw [← preimage_inter]
    exact ((PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
      (hE.1.inter hf).nullMeasurableSet).symm
  surj M hM := by
    refine ⟨WithLp.toLp 2 ⁻¹' (quotientMap ⁻¹' M), ⟨?_, ?_⟩, ?_⟩
    · exact (by fun_prop : Continuous (WithLp.toLp 2 : (Fin 3 → ℝ) → Cover)).measurable
        (measurable_q hM)
    · intro x n
      simp only [mem_preimage]
      have : WithLp.toLp 2 (x + fun i => (n i : ℝ)) = WithLp.toLp 2 x + latticeVector n := rfl
      rw [this, q_add_lattice]
    · show quotientMap '' (WithLp.ofLp ⁻¹' (WithLp.toLp 2 ⁻¹' (quotientMap ⁻¹' M))) = M
      exact image_preimage_eq M q_surj

theorem closure_C_reading_profile : type_of% @ReaderC.reading_profile := by
  intro V hV0 hV1
  have h := bridgeC.isLeast ⟨hV0, hV1⟩
  rw [profile_eq_C]
  obtain ⟨E, hE, hlt, hv, hp⟩ := h.1
  have hVS : ∀ E, E ∈ ReaderC.VolSets V ↔ GoodC E ∧ ReaderC.perimeter E < ⊤ ∧
      ReaderC.torusVol E = ENNReal.ofReal V := by
    intro E; simp only [ReaderC.VolSets, mem_setOf_eq, GoodC, and_assoc]
  refine ⟨le_antisymm ?_ ?_, E, (hVS E).2 ⟨hE, hlt, hv⟩, hp⟩
  · exact (iInf₂_le E ((hVS E).2 ⟨hE, hlt, hv⟩)).trans_eq hp
  · refine le_iInf₂ fun T hT => ?_
    obtain ⟨a, b, c⟩ := (hVS T).1 hT
    exact h.2 ⟨T, a, b, c, rfl⟩


/-! ## Missing bridges (named Props, not proved in this run) -/

/-- Bridge (1): every isometry of the frozen torus lifts to a Euclidean isometry of the cover that
maps lattice cosets to lattice cosets, and every such Euclidean isometry descends. -/
def TorusIsometryLift : Prop :=
  (∀ φ : Torus ≃ᵢ Torus, ∃ g : Cover ≃ᵢ Cover, ReaderA.IsTorusIsometryLift g ∧
    ∀ x, quotientMap (g x) = φ (quotientMap x)) ∧
  (∀ g : Cover ≃ᵢ Cover, ReaderA.IsTorusIsometryLift g →
    ∃ φ : Torus ≃ᵢ Torus, ∀ x, quotientMap (g x) = φ (quotientMap x))

/-- Bridge (2), for reader B's centred regions: the canonical ball and tube are the images of the
reader's periodized ball and tube (on the listed ranges), and the canonical slab is the image of
the reader's slab translated by `V/2` along the first axis. -/
def RegionBridge : Prop :=
  ∀ V : ℝ, 0 < V → V ≤ 1 / 2 →
    quotientMap '' ReaderB.ballR V = canonicalBall V ∧
    quotientMap '' ReaderB.tubeR V = {x : Torus | ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 < Real.sqrt (V / Real.pi) ^ 2} ∧
    quotientMap '' ((fun x => x - WithLp.toLp 2 (Pi.single 0 (V / 2))) '' ReaderB.slabR V) =
      canonicalSlab V

end
end CubicClosure

#print axioms CubicClosure.closure_A_reading_profile
#print axioms CubicClosure.closure_A_reading_profile_iInf
#print axioms CubicClosure.closure_A_reading_complements
#print axioms CubicClosure.closure_B_readingProfile
#print axioms CubicClosure.closure_B_readingComplement
#print axioms CubicClosure.closure_C_reading_profile
