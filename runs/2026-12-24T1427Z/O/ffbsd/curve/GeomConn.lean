import Closure.FFCurveNormSmooth
import Closure.FFCurveConstAlg
import OAI.NumberTheory.Transcendence.Geo.An.GeomTest
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.GenericConnected

/-!
# Geometric connectedness of the normalization over the constants (general tool)

Run 2026-12-24T1427Z, piece (iv) of the curve-model route (`runs/2026-12-24T1227Z/O/ffbsd/CURVE_ROUTE.md`): for an
OpenAI base curve `B`, `φ : K(B) → K` finite separable with `Spec K → B.X` a `B.k`-morphism, and `K ⊗[B.k] k̄` a
domain (`FFCurveFin.isDomain_tensor`: true when `B.k` is algebraically closed in `K`), the normalization of `B.X` in
`K` is geometrically connected over `B.k`. Route: OpenAI's `geometricallyConnected_test` (one algebraically closed
test field suffices for a finite-type morphism), then the fibre over `k̄` is the image of the dominant base change
of `Spec K → X`, and that base change is `Spec (K ⊗ k̄)`, irreducible.
-/

namespace FFCurveFin

open AlgebraicGeometry CategoryTheory Limits OAI.AlgebraicGeometry.FunctionFieldBSD
open scoped TensorProduct

theorem irreducible_of_pb {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra k Ω]
    [IsDomain (K ⊗[k] Ω)] {W : Scheme} {a : W ⟶ Sp K} {b : W ⟶ Sp Ω}
    (sq : IsPullback a b (Sp.map (algebraMap k K)) (Sp.map (algebraMap k Ω))) : IrreducibleSpace W := by
  let e : W ≅ Spec (.of (K ⊗[k] Ω)) := sq.isoPullback ≪≫ pullbackSpecIso k K Ω
  have : Nonempty W := ⟨e.inv (Nonempty.some inferInstance)⟩
  have : IsIntegral W := isIntegral_of_isOpenImmersion e.hom
  infer_instance

variable (B : Base) {K : Type} [Field K] (φ : B.X.functionField ⟶ CommRingCat.of K)
  [Algebra B.X.functionField K] (hφ : algebraMap B.X.functionField K = φ.hom)
  [FiniteDimensional B.X.functionField K] [Algebra.IsSeparable B.X.functionField K] [Algebra B.k K]

include hφ in
/-- **The normalization is geometrically connected over `B.k`** when `Spec K → B.X` lies over `B.k` and
`K ⊗[B.k] k̄` is a domain. -/
theorem geomConn (hπ : genMap φ ≫ B.π = Sp.map (algebraMap B.k K))
    (hdom : IsDomain (K ⊗[B.k] AlgebraicClosure B.k)) : GeometricallyConnected (πX B φ) := by
  have := normProper B φ hφ
  let j : Sp (AlgebraicClosure B.k) ⟶ Sp B.k := Sp.map (algebraMap B.k (AlgebraicClosure B.k))
  refine Scheme.Hom.geometricallyConnected_test (𝟙 (Sp B.k))
    (⟨j⟩ : (Sp B.k).pt (AlgebraicClosure B.k)) (πX B φ) (fun p => ?_)
  have e := p.property
  rw [Scheme.pt.pt_id] at e
  rw [show p.val.hom = j from congrArg Scheme.pt.hom e]
  have sq := IsPullback.of_hasPullback (πX B φ) j
  have : UniversallyOpen (pullback.fst (πX B φ) j) := MorphismProperty.of_isPullback sq.flip inferInstance
  have pb := IsPullback.of_hasPullback (genMap φ).toNormalization (pullback.fst (πX B φ) j)
  have hcomp : (genMap φ).toNormalization ≫ πX B φ = Sp.map (algebraMap B.k K) := by
    rw [πX, ← Category.assoc, Scheme.Hom.toNormalization_fromNormalization, hπ]
  have big := pb.paste_vert sq
  rw [hcomp] at big
  have := irreducible_of_pb big
  have := Scheme.Hom.isDominant_baseChange_of_isOpenMap pb (pullback.fst (πX B φ) j).isOpenMap
  have : IrreducibleSpace ↥(pullback (πX B φ) j) :=
    (pullback.snd (genMap φ).toNormalization (pullback.fst (πX B φ) j)).irreducibleSpace_target
  infer_instance

end FFCurveFin
