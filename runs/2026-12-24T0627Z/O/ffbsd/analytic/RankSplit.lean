import Readings.FFBSDB
import Closure.FFBSDHalf

/-!
# O176 FunctionFieldBSD: reader B's rank claim = an order claim from SOME half-plane + convergence on `Re s > 3/2`

Run 2026-12-24T0627Z. Reader B's `reading_ffbsd_rank` asks for a meromorphic `f` with `f = LFun` on `3/2 < Re s`
(`IsContinuation`, from the brief's sentence "the product converges for Re s > 3/2") and `ord_{s=1} f = rank`.
OpenAI's `TheoremA` gives a continuation from SOME half-plane (`BSD.Continuation`, `∃ c`) and no half-plane of
convergence. `rank_iff`, at every universe and for reader B's own definitions only: for each datum, reader B's
conclusion holds iff

* (order part) some meromorphic `g` agrees with `LFun` on some half-plane `c < Re s` and has order `rank` at `1`, and
* (convergence part) some meromorphic `f` agrees with `LFun` on `3/2 < Re s`.

The order part is what OpenAI's `TheoremA` states (through `FFBSDLRank.order_and_leading`, once the local factors and
places are matched); the convergence part is Weil's bound for the Euler product, which `TheoremA` does not state.
-/

open CategoryTheory Limits AlgebraicGeometry MonObj CartesianMonoidalCategory MonoidalCategory
open Filter Topology

namespace FFBSDRankSplit

open ReaderFFBSDB

universe u

theorem rank_iff (D : CurveData.{u}) (A : AbelianVariety D.K) (ℓ : ℕ) [Fact ℓ.Prime]
    (T : ∀ x : D.Place, TateData A ℓ (Lx D x) (Gx D x) (Gx.toAut D x))
    (F : ∀ x : D.Place, Gx D x) (emb : ℚ_[ℓ] →+* ℂ) :
    (∃ (r : ℕ) (f : ℂ → ℂ), Module.rank ℤ (AP A D.K) = r ∧ IsContinuation T F emb f ∧
        meromorphicOrderAt f 1 = (r : ℤ)) ↔
      ((∃ (r : ℕ) (c : ℝ) (g : ℂ → ℂ), Module.rank ℤ (AP A D.K) = r ∧ MeromorphicOn g Set.univ ∧
          (∀ s : ℂ, c < s.re → g s = LFun D T F emb s) ∧ meromorphicOrderAt g 1 = (r : ℤ)) ∧
        ∃ f : ℂ → ℂ, IsContinuation T F emb f) := by
  constructor
  · rintro ⟨r, f, hr, hf, ho⟩
    exact ⟨⟨r, 3 / 2, f, hr, hf.1, hf.2, ho⟩, f, hf⟩
  · rintro ⟨⟨r, c, g, hr, hg, hgE, ho⟩, f, hf⟩
    refine ⟨r, f, hr, hf, ?_⟩
    have hEq : Set.EqOn f g {s : ℂ | max c (3 / 2) < s.re} := by
      intro s hs
      have hs' : max c (3 / 2) < s.re := hs
      rw [hf.2 s (lt_of_le_of_lt (le_max_right _ _) hs'), hgE s (lt_of_le_of_lt (le_max_left _ _) hs')]
    have hev := FFBSDHalf.eventuallyEq_of_eqOn_open hf.1 hg (FFBSDHalf.halfPlane_open _)
      (FFBSDHalf.halfPlane_nonempty _) hEq 1
    rw [meromorphicOrderAt_congr hev, ho]

end FFBSDRankSplit
