import Readings.TateA
import Readings.TateB

/-!
# Reader A's Galois action and projection are reader B's, on schemes (run 2026-12-26T1227Z)

Piece (a6), step (iii), of `runs/2026-12-26T0827Z/O/tate/A_ROUTE.md` (O176 TateDivisorsSurface): reader A's `X_K`
is the object `Xo (pullback.fst f _ ≫ f)` of its site, whose scheme is reader B's `Xbar f K`; the underlying scheme
morphisms of reader A's `proj f K` and `galAut f σ` are reader B's `pullback.fst f _` and `conj f K σ`.
-/

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TateAGal

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ ReaderTateA.SpecK k)
  (K : Type u) [Field K] [Algebra k K]

/-- Reader A's `X_K` is reader B's `Xbar f K`. -/
lemma xk_left : (ReaderTateA.XKo f K).left = ReaderTateB.Xbar f K := rfl

/-- Reader A's projection `X_K ⟶ X` is reader B's first projection. -/
lemma proj_left : (ReaderTateA.proj f K).left = pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) := rfl

/-- **Reader A's Galois action on `X_K` is reader B's `conj`.** -/
lemma galAut_left (σ : K ≃ₐ[k] K) : (ReaderTateA.galAut f σ).left = ReaderTateB.conj f K σ := by
  apply pullback.hom_ext
  · simp [ReaderTateA.galAut, ReaderTateB.conj, ReaderTateA.specMap, ReaderTateA.specAut, pullback.map]
    rfl
  · simp [ReaderTateA.galAut, ReaderTateB.conj, ReaderTateA.specMap, ReaderTateA.specAut, pullback.map]
    rfl

end TateAGal

#print axioms TateAGal.galAut_left
