import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

/-!
# O176 TateDivisorsSurface, reader B, piece (d)(b): a smooth surface over a field has Krull dimension at most 2
(run 2026-12-23T2227Z)

`SmoothOfRelativeDimension 2 f` for `f : X ⟶ Spec k` gives `Order.krullDim X ≤ 2`, from OpenAI's library
(`Scheme.Hom.dim_eq_iSup_rdim`: the dimension of a smooth `k`-scheme is the supremum of its relative dimensions;
`Scheme.Hom.smoothOfRelativeDimension_iff_rdim`: every relative dimension is `2`) and
`Scheme.topologicalKrullDim_eq` (topological dimension = order dimension of the points).
-/

open CategoryTheory AlgebraicGeometry

namespace TateBDim

theorem krullDim_le (k : Type) [Field k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 2 f] : Order.krullDim X ≤ 2 := by
  obtain ⟨hs, hd⟩ := (Scheme.Hom.smoothOfRelativeDimension_iff_rdim (f := f) (n := 2)).mp inferInstance
  rw [← Scheme.topologicalKrullDim_eq, Scheme.Hom.dim_eq_iSup_rdim f]
  refine iSup_le fun x => ?_
  rw [hd x]
  rfl

end TateBDim
