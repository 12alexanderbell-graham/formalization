import Closure.TateBClose
import Closure.TateBProj
import Closure.TateBDim

/-!
# O176 TateDivisorsSurface, reader B: both reading claims at universe 0, with no bridge left
(run 2026-12-23T2227Z)

`TateBClose.SurfaceBridge` (run 2026-12-23T2027Z's named bridge, piece (d)) is proved here:
* (a) reader B's `IsProjectiveOver f` (a closed immersion into `ℙⁿ_k = Proj k[x₀..xₙ]` over `k`) gives OpenAI's
  `Projective f` (`TateBProj.projective_of`: `Proj k[x] → Spec k × Proj ℤ[x]` is a closed immersion,
  `TateBProj.isClosedImmersion_h`, Mathlib's `Proj.map` along `ℤ[x] → k[x]` checked chart by chart);
* (b) `SmoothOfRelativeDimension 2 f` over a field gives `Order.krullDim X ≤ 2` (`TateBDim.krullDim_le`, from OpenAI's
  `Scheme.Hom.dim_eq_iSup_rdim`).

So reader B's two claims hold EXACTLY as reader B states them, at universe 0, from OpenAI's frozen theorems
`Comparator.tate_divisors_surface_integral` / `Comparator.tate_divisors_surface` (`closure_B_integral`,
`closure_B_rational`). Reader B states every universe `u`; Mathlib at the pin has no change of universe for schemes,
so the other universes stay open.
-/

open CategoryTheory AlgebraicGeometry

namespace TateBSurface

/-- **Piece (d) proved: `TateBClose.SurfaceBridge`.** -/
theorem surfaceBridge : TateBClose.SurfaceBridge := fun k _ _ X f _ hf =>
  ⟨TateBProj.projective_of k X f hf, TateBDim.krullDim_le k X f⟩

/-- **Reader B's integral claim at universe 0, from OpenAI's frozen integral theorem, unconditionally.** -/
theorem closure_B_integral :
    ∀ (k : Type) [Field k] [Finite k]
      (X : Scheme.{0}) (f : X ⟶ Spec (.of k))
      [SmoothOfRelativeDimension 2 f] (hf : ReaderTateB.IsProjectiveOver f)
      (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
      (K : Type) [Field K] [Algebra k K] [IsAlgClosure k K],
      Set.range (ReaderTateB.clZ f K ℓ hℓ) = { a | ∀ σ : K ≃ₐ[k] K, ReaderTateB.gal f K ℓ σ a = a } :=
  TateBClose.closure_B_integral surfaceBridge

/-- **Reader B's rational claim at universe 0, from OpenAI's frozen rational theorem, unconditionally.** -/
theorem closure_B_rational :
    ∀ (k : Type) [Field k] [Finite k]
      (X : Scheme.{0}) (f : X ⟶ Spec (.of k))
      [SmoothOfRelativeDimension 2 f] (hf : ReaderTateB.IsProjectiveOver f)
      (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
      (K : Type) [Field K] [Algebra k K] [IsAlgClosure k K],
      Set.range (ReaderTateB.clQ f K ℓ hℓ) =
        { v | ∀ σ : K ≃ₐ[k] K, (ReaderTateB.gal f K ℓ σ).baseChange ℚ_[ℓ] v = v } :=
  TateBClose.closure_B_rational surfaceBridge

end TateBSurface
