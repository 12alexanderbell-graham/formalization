import Closure.FFBSDEulerB
import Closure.FFUnivRankLowerB

/-!
# Reader B's rank claim for FunctionFieldBSD at every universe, from OpenAI's frozen `TheoremA` (row O176)

Run 2026-12-25T0827Z. For reader B's curve `D : CurveData.{u}`, run 1227Z's `FFBSDEulerB.reading_ffbsd_rank_B_of_conv`
(universe 0, convergence part as hypothesis) applies to `FFUniv.lowerCurve D` with `FFUniv.lowerAVB D A`, the lowered
Tate data `FFUniv.lowerTate` and the Frobenius elements moved along `gxB`; `FFUniv.lfun_lowerB` and `FFUniv.rank_lowerB`
carry the L-function and the rank back.

**`reading_ffbsd_rank_B_univ_of_conv`**: reader B's rank claim (the statement of `ReaderFFBSDB.reading_ffbsd_rank`) at
every universe, given reader B's convergence part `hconv` (outside the claim by run 0627Z of 2026-12-24's Lean
equivalence and referee). The universe restriction is gone; `hconv` remains (statement level: NOT CLOSED).
-/

universe u

namespace FFBSDRankBUniv

open CategoryTheory AlgebraicGeometry MonObj ReaderFFBSDB

/-- **Reader B's rank claim at every universe, from OpenAI's frozen `TheoremA` and the convergence part alone.** -/
theorem reading_ffbsd_rank_B_univ_of_conv :
    ∀ (D : CurveData.{u}) (A : AbelianVariety D.K) (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ ringChar D.k →
    ∀ (T : ∀ x : D.Place, TateData A ℓ (Lx D x) (Gx D x) (Gx.toAut D x))
      (F : ∀ x : D.Place, Gx D x), (∀ x, IsGeomFrob D x (F x)) →
    ∀ (emb : ℚ_[ℓ] →+* ℂ), (∃ f : ℂ → ℂ, IsContinuation T F emb f) →
    ∃ (r : ℕ) (f : ℂ → ℂ), Module.rank ℤ (AP A D.K) = r ∧ IsContinuation T F emb f ∧
      meromorphicOrderAt f 1 = (r : ℤ) := by
  intro D A ℓ _ hℓ T F hF emb hconv
  have hL := FFUniv.lfun_lowerB.{u} D A ℓ T F emb
  have hℓ0 : ℓ ≠ ringChar (FFUniv.lowerCurve.{u, 0} D).k := by
    rw [show ringChar (FFUniv.lowerCurve.{u, 0} D).k = ringChar D.k from FFUniv.ringChar_eq (FFUniv.ekLow.{u, 0} D)]
    exact hℓ
  obtain ⟨f, hm, hfe⟩ := hconv
  obtain ⟨r, g, hr, ⟨hgm, hge⟩, ho⟩ := FFBSDEulerB.reading_ffbsd_rank_B_of_conv (FFUniv.lowerCurve.{u, 0} D)
    (FFUniv.lowerAVB.{u, 0} D A) ℓ hℓ0
    (fun x₀ => FFUniv.lowerTate.{u} D x₀ A ℓ (T (FFUniv.placeEquivB.{u, 0} D x₀)))
    (fun x₀ => FFUniv.gxB.{u, 0} D x₀ (F (FFUniv.placeEquivB.{u, 0} D x₀)))
    (fun x₀ => (FFUniv.frob_lower.{u} D x₀ _).mpr (hF _)) emb
    ⟨f, hm, fun s hs => (hfe s hs).trans (hL s).symm⟩
  exact ⟨r, g, (FFUniv.rank_lowerB.{u} D A r).mp hr, ⟨hgm, fun s hs => (hge s hs).trans (hL s)⟩, ho⟩

end FFBSDRankBUniv

#print axioms FFBSDRankBUniv.reading_ffbsd_rank_B_univ_of_conv
#print axioms FFUniv.lfun_lowerB
#print axioms FFUniv.rank_lowerB
#print axioms FFUniv.frob_lower
#print axioms FFUniv.lowerTate
