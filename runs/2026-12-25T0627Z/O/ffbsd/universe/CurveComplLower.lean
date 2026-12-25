import Closure.FFUnivCurveFFLower
import Closure.FFUnivComplLower
import Closure.FFCurveValEq

/-!
# Reader B's lowered curve: places, valuations and completions match (row O176)

Run 2026-12-25T0627Z. For reader B's `D : ReaderFFBSDB.CurveData.{max v w}` and `D₀ := lowerCurve D`:
* `hos_eq_maximalIdeal`, **`valuation_transport`** (general tools): the valuation of a DVR on its fraction field moves
  along compatible ring isomorphisms of the rings and the fields (Mathlib's `mem_integers_of_valuation_le_one` and run
  1627Z's `FFCurveFin.val_eq_of_le`), across universes;
* **`placeEquivB D : D₀.Place ≃ D.Place`**, `hv_val`: reader B's valuations correspond along `ffEquiv`;
* **`kvB D x₀ : D₀.Kv x₀ ≃+* D.Kv (placeEquivB D x₀)`**, `kvB_alg`: the completions, compatibly with `ffEquiv`.
-/

universe w v

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Topology IsDedekindDomain
open scoped WithZero

namespace FFUniv

/-- In a DVR, every height-one prime is the maximal ideal. -/
theorem hos_eq_maximalIdeal {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (p : HeightOneSpectrum R) : p = IsDiscreteValuationRing.maximalIdeal R :=
  HeightOneSpectrum.ext (IsLocalRing.eq_maximalIdeal p.isMaximal)

/-- **The valuation of a DVR along compatible isomorphisms of rings and fraction fields.** -/
theorem valuation_transport {R₀ R : CommRingCat} {K₀ K : Type*} [IsDomain R₀] [IsDiscreteValuationRing R₀] [Field K₀]
    [Algebra R₀ K₀] [IsFractionRing R₀ K₀] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] (eR : R ≃+* R₀) (eK : K₀ ≃+* K)
    (h : ∀ b : R, eK (algebraMap R₀ K₀ (eR b)) = algebraMap R K b) (a : K₀) :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K (eK a) =
      (IsDiscreteValuationRing.maximalIdeal R₀).valuation K₀ a := by
  let w : Valuation K₀ ℤᵐ⁰ :=
    ((IsDiscreteValuationRing.maximalIdeal R).valuation K).comap eK.toRingHom
  have hw : Function.Surjective w := fun g => by
    obtain ⟨c, hc⟩ := HeightOneSpectrum.valuation_surjective K (IsDiscreteValuationRing.maximalIdeal R) g
    exact ⟨eK.symm c, by simp [w, hc]⟩
  have key := FFCurveFin.val_eq_of_le ((IsDiscreteValuationRing.maximalIdeal R₀).valuation K₀) w
    (HeightOneSpectrum.valuation_surjective K₀ _) hw (fun c hc => by
      obtain ⟨r, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := R₀) K₀ c
        (fun p => by rw [hos_eq_maximalIdeal p]; exact hc)
      have : w (algebraMap R₀ K₀ r) = (IsDiscreteValuationRing.maximalIdeal R).valuation K
          (algebraMap R K (eR.symm r)) := by
        simp only [w, Valuation.comap_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← h, RingEquiv.apply_symm_apply]
      rw [this]
      exact HeightOneSpectrum.valuation_le_one _ _)
  exact (congrArg (fun u : Valuation K₀ ℤᵐ⁰ => u a) key).symm

/-- **Reader B's valuations along compatible isomorphisms of stalks and function fields**, for any two curves
(stated over variable curves, so that instance search sees reader B's own spellings). -/
theorem hv_transport {E : ReaderFFBSDB.CurveData.{v}} {D : ReaderFFBSDB.CurveData.{w}} (y : E.Place) (x : D.Place)
    (eR : D.R x ≃+* E.R y) (eK : E.K ≃+* D.K)
    (h : ∀ b : D.R x, eK (algebraMap (E.R y) E.K (eR b)) = algebraMap (D.R x) D.K b) (a : E.K) :
    (D.hv x).valuation D.K (eK a) = (E.hv y).valuation E.K a :=
  valuation_transport (R₀ := E.C.presheaf.stalk y.1) (R := D.C.presheaf.stalk x.1) eR eK h a

variable (D : ReaderFFBSDB.CurveData.{max v w})

/-- **Reader B's places of the lowered curve are those of `D`.** -/
noncomputable def placeEquivB : (lowerCurve.{w, v} D).Place ≃ D.Place where
  toFun x₀ := ⟨ptC.{w, v} D x₀.1, isClosed_ptC.{w, v} D x₀.2⟩
  invFun x := ⟨(ptHomeo.{w, v} D).symm x.1, by
    have := (ptHomeo.{w, v} D).symm.isClosed_image.mpr x.2
    rwa [Set.image_singleton] at this⟩
  left_inv x₀ := Subtype.ext ((ptHomeo.{w, v} D).symm_apply_apply x₀.1)
  right_inv x := Subtype.ext ((ptHomeo.{w, v} D).apply_symm_apply x.1)

theorem placeEquivB_val (x₀ : (lowerCurve.{w, v} D).Place) : (placeEquivB.{w, v} D x₀).1 = ptC.{w, v} D x₀.1 := rfl

/-- **Reader B's valuations correspond along `ffEquiv`.** -/
theorem hv_val (x₀ : (lowerCurve.{w, v} D).Place) (a : (lowerCurve.{w, v} D).K) :
    (D.hv (placeEquivB.{w, v} D x₀)).valuation D.K (ffEquiv.{w, v} D a) =
      ((lowerCurve.{w, v} D).hv x₀).valuation (lowerCurve.{w, v} D).K a := by
  exact hv_transport x₀ (placeEquivB.{w, v} D x₀) (stalkEquiv.{w, v} D x₀.1) (ffEquiv.{w, v} D)
    (ffEquiv_algebraMap.{w, v} D x₀.1) a

/-- `K₀` and `K` with the corresponding valuations. -/
noncomputable def withValB (x₀ : (lowerCurve.{w, v} D).Place) :
    WithVal (((lowerCurve.{w, v} D).hv x₀).valuation (lowerCurve.{w, v} D).K) ≃+*
      WithVal ((D.hv (placeEquivB.{w, v} D x₀)).valuation D.K) :=
  (WithVal.equiv _).trans ((ffEquiv.{w, v} D).trans (WithVal.equiv _).symm)

theorem valued_withValB (x₀ : (lowerCurve.{w, v} D).Place) (y) :
    Valued.v (withValB.{w, v} D x₀ y) = Valued.v y :=
  hv_val.{w, v} D x₀ _

/-- **Reader B's completions of the lowered curve and of `D` at corresponding places.** -/
noncomputable def kvB (x₀ : (lowerCurve.{w, v} D).Place) :
    (lowerCurve.{w, v} D).Kv x₀ ≃+* D.Kv (placeEquivB.{w, v} D x₀) :=
  (HeightOneSpectrum.adicCompletion.equiv _ _).trans
    ((UniformSpace.Completion.mapRingEquiv (withValB.{w, v} D x₀)
      (continuous_of_valued_eq _ (valued_withValB.{w, v} D x₀))
      (continuous_of_valued_eq (withValB.{w, v} D x₀).symm (fun y => by
        rw [← valued_withValB.{w, v} D x₀, RingEquiv.apply_symm_apply]))).trans
      (HeightOneSpectrum.adicCompletion.equiv _ _).symm)

/-- **`kvB` is compatible with the maps from the function fields.** -/
theorem kvB_alg (x₀ : (lowerCurve.{w, v} D).Place) (a : (lowerCurve.{w, v} D).K) :
    kvB.{w, v} D x₀ (algebraMap (lowerCurve.{w, v} D).K ((lowerCurve.{w, v} D).Kv x₀) a) =
      algebraMap D.K (D.Kv (placeEquivB.{w, v} D x₀)) (ffEquiv.{w, v} D a) := by
  have hc := continuous_of_valued_eq _ (valued_withValB.{w, v} D x₀)
  change (HeightOneSpectrum.adicCompletion.equiv _ _).symm (UniformSpace.Completion.mapRingHom
    (withValB.{w, v} D x₀).toRingHom hc (((WithVal.equiv (((lowerCurve.{w, v} D).hv x₀).valuation
      (lowerCurve.{w, v} D).K)).symm a : WithVal _) : UniformSpace.Completion _)) = _
  exact (congrArg _ (UniformSpace.Completion.mapRingHom_coe (f := (withValB.{w, v} D x₀).toRingHom) hc _)).trans rfl

end FFUniv
