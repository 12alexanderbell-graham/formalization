import Closure.UnivTateBInv
import Closure.ExtSandwich

/-!
# O176 TateDivisorsSurface, reader B: the Kummer boundary commutes with pullback, at EVERY universe
(run 2026-12-26T0427Z)

Run 2026-12-23T1827Z's `TateBDeltaPull` (universe 0) with `Scheme.{0}` replaced by `Scheme.{u}` and its
`TateBPullZB.pullH_eq` replaced by the universe-polymorphic `UnivTateBInv.pullH_eq`; proofs unchanged. Mathlib, reader
B and `ExtSandwich` only.

* `kummerMap g N : g^*(kummer Z N) ⟶ kummer Y N` (`muMap`, `gmMap`, `gmMap`);
* **`delta_pull`**: `pullH g (muMap g N) (m+1) (L ∘ δ_Z) = (pullH g (gmMap g) m L) ∘ δ_Y`.
-/

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian

universe u

namespace UnivTateBDeltaPull

noncomputable section

variable {Y Z : Scheme.{u}} (g : Y ⟶ Z) (N : ℕ)

/-- Reader B's pullback of the Kummer sequence of `Z` maps to the Kummer sequence of `Y`. -/
def kummerMap : (ReaderTateB.kummer Z N).map (ReaderTateB.pull g) ⟶ ReaderTateB.kummer Y N where
  τ₁ := ReaderTateB.muMap g N
  τ₂ := ReaderTateB.gmMap g
  τ₃ := ReaderTateB.gmMap g
  comm₁₂ := ReaderTateB.muMap_ι g N
  comm₂₃ := by
    change ReaderTateB.gmMap g ≫ (N • 𝟙 (ReaderTateB.Gm Y)) =
      (ReaderTateB.pull g).map (N • 𝟙 (ReaderTateB.Gm Z)) ≫ ReaderTateB.gmMap g
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
      Category.id_comp, Category.comp_id]

/-- **The Kummer boundary commutes with reader B's pullback, at every universe.** -/
theorem delta_pull (hZ : (ReaderTateB.kummer Z N).ShortExact) (hY : (ReaderTateB.kummer Y N).ShortExact) (m : ℕ)
    (L : ReaderTateB.Hn Z (ReaderTateB.Gm Z) m) :
    ReaderTateB.pullH g (ReaderTateB.muMap g N) (m + 1) (L.comp hZ.extClass rfl) =
      (ReaderTateB.pullH g (ReaderTateB.gmMap g) m L).comp hY.extClass rfl := by
  have h1 := UnivTateBInv.pullH_eq g (ReaderTateB.muMap g N) (m + 1) (L.comp hZ.extClass rfl)
  have h2 := UnivTateBInv.pullH_eq g (ReaderTateB.gmMap g) m L
  have h3 := ExtSandwich.pullExt_extClass (ReaderTateB.pull g) hZ hY (kummerMap g N) (ReaderTateB.constMap g) L
  refine h1.trans (h3.trans ?_)
  exact congrArg (fun e : ReaderTateB.Hn Y (ReaderTateB.Gm Y) m => e.comp hY.extClass rfl) h2.symm

end

end UnivTateBDeltaPull

#print axioms UnivTateBDeltaPull.delta_pull
