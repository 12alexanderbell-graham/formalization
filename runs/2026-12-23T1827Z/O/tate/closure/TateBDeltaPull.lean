import Readings.TateB
import Closure.ExtSandwich

/-!
# O176 TateDivisorsSurface, reader B: the Kummer boundary commutes with pullback (run 2026-12-23T1827Z)

Piece (c), step (iii) of the closure plan (`STATE.md`, run 2026-12-23T1627Z), reader B's side. Mathlib and reader B
only. At universe 0.

OpenAI's cycle class `cycleZ` is `pullZ (pullback.fst) ∘ c1` (boundary on `X`, then pullback to `X̄`); reader B's `cl`
is `delta ∘ picBar` (pullback to `X̄`, then boundary on `X̄`). They meet by naturality of the Kummer boundary under
pullback, proved here for every `g : Y ⟶ Z`, every `N`, every degree and any short-exactness proofs:

* `kummerMap g N : g^*(kummer Z N) ⟶ kummer Y N` (`muMap`, `gmMap`, `gmMap`);
* **`delta_pull`**: `pullH g (muMap g N) (m+1) (L ∘ δ_Z) = (pullH g (gmMap g) m L) ∘ δ_Y`.
-/

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian

namespace TateBPullZB

/-- Reader B's `pullH` in the normal form of `ExtSandwich.pullExt` (Mathlib and reader B only). -/
lemma pullH_eq {Y Z : Scheme.{0}} (g : Y ⟶ Z) {G : ReaderTateB.Sh Z} {F : ReaderTateB.Sh Y}
    (φ : (ReaderTateB.pull g).obj G ⟶ F) (m : ℕ) (y : ReaderTateB.Hn Z G m) :
    ReaderTateB.pullH g φ m y = ExtSandwich.pullExt (ReaderTateB.pull g) (ReaderTateB.constMap g) φ y := by
  change ((Ext.mk₀ (ReaderTateB.constMap g)).comp (y.mapExactFunctor (ReaderTateB.pull g)) (zero_add m)).comp
    (Ext.mk₀ φ) (add_zero m) = _
  exact Ext.comp_assoc_of_third_deg_zero _ _ _ _

end TateBPullZB

namespace TateBDeltaPull

noncomputable section

variable {Y Z : Scheme.{0}} (g : Y ⟶ Z) (N : ℕ)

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

/-- **The Kummer boundary commutes with reader B's pullback.** -/
theorem delta_pull (hZ : (ReaderTateB.kummer Z N).ShortExact) (hY : (ReaderTateB.kummer Y N).ShortExact) (m : ℕ)
    (L : ReaderTateB.Hn Z (ReaderTateB.Gm Z) m) :
    ReaderTateB.pullH g (ReaderTateB.muMap g N) (m + 1) (L.comp hZ.extClass rfl) =
      (ReaderTateB.pullH g (ReaderTateB.gmMap g) m L).comp hY.extClass rfl := by
  have h1 := TateBPullZB.pullH_eq g (ReaderTateB.muMap g N) (m + 1) (L.comp hZ.extClass rfl)
  have h2 := TateBPullZB.pullH_eq g (ReaderTateB.gmMap g) m L
  have h3 := ExtSandwich.pullExt_extClass (ReaderTateB.pull g) hZ hY (kummerMap g N) (ReaderTateB.constMap g) L
  refine h1.trans (h3.trans ?_)
  exact congrArg (fun e : ReaderTateB.Hn Y (ReaderTateB.Gm Y) m => e.comp hY.extClass rfl) h2.symm

end

end TateBDeltaPull
