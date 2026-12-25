import Readings.TateB
import Closure.TateBDim
import OAI.ArithmeticGeometry.FunctionField.LineBundles
import Closure.UnivSurfaceLower

/-! Run 2026-12-25T2027Z (module `Closure.UnivReaderLower` of manifest line O-tatediv-b; local output
`TestSurface_out.txt`): reader B's `PP`, `PPstr` and `IsProjectiveOver`
are the inputs of `UnivSurfaceLower.lower_surface` by `rfl`, and its conclusion is OpenAI's `Projective` by `exact`.
**`reader_lower`**: reader B's surface hypotheses at EVERY universe `u` (`k` finite, `SmoothOfRelativeDimension 2 f`,
`IsProjectiveOver f`) give a lowering `(k₀, X₀, f₀)` to universe 0 that satisfies OpenAI's three hypotheses
(`Smooth`, `Projective`, `krullDim ≤ 2`) of `Comparator.tate_divisors_surface(_integral)`: run 2026-12-23T2227Z's
`SurfaceBridge` at every universe, up to the lowering. -/

universe u

open CategoryTheory AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

example (k : Type u) [Field k] (n : ℕ) :
    ReaderTateB.PP k n = Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) := rfl

example (k : Type u) [Field k] (n : ℕ) : ReaderTateB.PPstr k n = UnivProjProd.str (Fin (n + 1)) k := rfl

theorem reader_lower (k : Type u) [Field k] [Finite k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 2 f] (hf : ReaderTateB.IsProjectiveOver f) :
    ∃ (k₀ : Type) (_ : Field k₀) (_ : Finite k₀) (c : k₀ ≃+* k) (X₀ : Scheme.{0}) (f₀ : X₀ ⟶ Spec (.of k₀))
      (eX : FFUniv.schemeLift.{u, 0}.obj X₀ ≅ X),
      FFUniv.schemeLift.{u, 0}.map f₀ = eX.hom ≫ f ≫ (FFUniv.specLiftIso.{u, 0} c).hom ∧
      SmoothOfRelativeDimension 2 f₀ ∧ Smooth f₀ ∧ OAI.ArithmeticGeometry.FunctionField.Projective f₀ ∧
      Order.krullDim X₀ ≤ 2 := by
  obtain ⟨n, i, hi, hcomp⟩ := hf
  obtain ⟨k₀, hk₀, hfin, c, X₀, f₀, eX, h1, h2, g₀, hg₀⟩ :=
    @UnivSurfaceLower.lower_surface (Fin (n + 1)) _ k _ _ X f _ i hi hcomp
  exact ⟨k₀, hk₀, hfin, c, X₀, f₀, eX, h1, h2, SmoothOfRelativeDimension.smooth 2 f₀,
    ⟨Fin (n + 1), inferInstance, g₀, hg₀⟩, TateBDim.krullDim_le k₀ X₀ f₀⟩

#print axioms reader_lower
