import Readings.TateA
import Closure.TateBProj
import Closure.TateBDim

/-!
# O176 TateDivisorsSurface, reader A: the surface hypotheses give OpenAI's (run 2026-12-23T2227Z)

The general tool of `TateBProj` applied to a second blind reader: reader A's `IsSmoothProjectiveSurface f`
(smooth of relative dimension 2, proper, a closed immersion into `ℙᴺ_k = Proj k[x₀..x_N]` over `k`, nonempty) gives
OpenAI's hypotheses `Smooth f`, `Projective f` and `Order.krullDim X ≤ 2`, at universe 0. The rest of reader A's
closure (the big étale site against OpenAI's comparator data) is not attempted here.
-/

open CategoryTheory AlgebraicGeometry

namespace TateASurface

theorem surface_A (k : Type) [Field k] (X : Scheme.{0}) (f : X ⟶ ReaderTateA.SpecK k)
    (hX : ReaderTateA.IsSmoothProjectiveSurface f) :
    Smooth f ∧ OAI.ArithmeticGeometry.FunctionField.Projective f ∧ Order.krullDim X ≤ 2 := by
  have := hX.smooth
  obtain ⟨N, i, hi, rfl⟩ := hX.projective
  exact ⟨SmoothOfRelativeDimension.smooth 2 (i ≫ ReaderTateA.ProjSpace.toSpecK k N),
    @TateBProj.projective_comp k _ N X i hi, TateBDim.krullDim_le k X (i ≫ ReaderTateA.ProjSpace.toSpecK k N)⟩

end TateASurface
