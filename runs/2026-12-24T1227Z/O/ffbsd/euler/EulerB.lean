import Closure.FFBSDLocalB
import Closure.FFBSDLRank
import Closure.FFBSDRankSplit

/-!
# O176 FunctionFieldBSD: reader B's Euler product IS OpenAI's, and reader B's rank claim from OpenAI's `TheoremA`

Run 2026-12-24T1227Z, route step 1 of `../../../../2026-12-24T1027Z/O/ffbsd/ROUTE.md`. For reader B's curve `D`
(universe 0), its abelian variety `AB` and OpenAI's model `G` of it (`BSD.Covers`):

* `cast_ne_zero`: reader B's `ℓ ≠ ringChar k` gives `(ℓ : K) ≠ 0`;
* **`lfun_eq_euler`**: reader B's `LFun D T F emb s` equals OpenAI's Euler product `∏' v, (atShift v.q (P v) s)⁻¹`
  (`FFBSDLRank.euler`) at EVERY `s`, for OpenAI's local polynomials `P`, every family of `TateData`, every family of
  geometric Frobenius elements and every embedding `ℚ_ℓ → ℂ` (both sides are Lean's `tprod`, reindexed along
  `FFBSDCurve.places`; each factor by `FFBSDLocalB.euler_factor`);
* `rank_eq`: `rank_ℤ A(K)` (reader B) is OpenAI's `BSD.rank`;
* **`rank_order_B`**: the order part of reader B's rank claim (`FFBSDRankSplit.rank_iff`) from OpenAI's frozen
  `TheoremA`: some meromorphic `g` agrees with reader B's `LFun` on a right half-plane and has order `rank A(K)` at 1;
* **`reading_ffbsd_rank_B_of_conv`**: reader B's rank claim, at universe 0, from `TheoremA` and the convergence part
  alone (some meromorphic `f` agrees with `LFun` on `3/2 < Re s`), which run 0627Z's referee judged background, not
  part of the claim (`runs/2026-12-24T0627Z/O/ffbsd/referee/REFEREE.md`).
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence MonObj
open OAI.AlgebraicGeometry.FunctionFieldBSD ReaderFFBSDB FFBSDCurve
open Filter Topology

noncomputable section

namespace FFBSDEulerB

/-- Reader B's `ℓ ≠ char k` makes `ℓ` invertible in `K`. -/
theorem cast_ne_zero {D : CurveData.{0}} (ℓ : ℕ) [hl : Fact ℓ.Prime] (h : ℓ ≠ ringChar D.k) :
    (ℓ : D.K) ≠ 0 := by
  intro h0
  have hd := (CharP.cast_eq_zero_iff (base D).K (base D).p ℓ).mp h0
  have hp : (ringChar D.k).Prime := CharP.char_is_prime D.k (ringChar D.k)
  exact h ((Nat.prime_dvd_prime_iff_eq hp hl.out).mp hd).symm

/-- **Reader B's Euler product is OpenAI's**, at every `s`. -/
theorem lfun_eq_euler {D : CurveData.{0}} (G : AGp (Sp D.K)) (AB : AbelianVariety D.K) (he : G.over = AB.X)
    (hg : (he ▸ G.overGrp : GrpObj AB.X) = AB.grp) (ℓ : ℕ) [Fact ℓ.Prime] (a : G.AbVar)
    (hℓ : (ℓ : D.K) ≠ 0) (P : (base D).V → Polynomial ℚ) (hP : BSD.LocalPolynomials (base D) G P)
    (T : ∀ x : D.Place, TateData AB ℓ (Lx D x) (Gx D x) (Gx.toAut D x))
    (F : ∀ x : D.Place, Gx D x) (hF : ∀ x, IsGeomFrob D x (F x)) (emb : ℚ_[ℓ] →+* ℂ) (s : ℂ) :
    LFun D T F emb s = FFBSDLRank.euler (base D) P s := by
  unfold LFun FFBSDLRank.euler
  refine ((places D).tprod_eq _).symm.trans (tprod_congr fun v => ?_)
  exact congrArg (·⁻¹)
    (FFBSDLocalB.euler_factor (places D v) G AB he hg ℓ a hℓ (P v) (hP v) (F _) (hF _) (T _) emb s)

/-- Reader B's points over `K` are OpenAI's rational points. -/
def ratEquiv {D : CurveData.{0}} (G : AGp (Sp D.K)) (AB : AbelianVariety D.K) (he : G.over = AB.X)
    (hg : (he ▸ G.overGrp : GrpObj AB.X) = AB.grp) : G.ratPt ≃+ AP AB D.K :=
  FFBSDPtEquiv.ptEquiv G AB he hg D.K

/-- `rank_ℤ A(K)` (reader B) is OpenAI's `BSD.rank`. -/
theorem rank_eq {D : CurveData.{0}} (G : AGp (Sp D.K)) (AB : AbelianVariety D.K) (he : G.over = AB.X)
    (hg : (he ▸ G.overGrp : GrpObj AB.X) = AB.grp) (hmw : Module.Finite ℤ G.ratPt) :
    Module.rank ℤ (AP AB D.K) = (BSD.rank (base D) G : Cardinal) := by
  rw [show BSD.rank (base D) G = Module.finrank ℤ G.ratPt from rfl, Module.finrank_eq_rank]
  exact ((ratEquiv G AB he hg).toIntLinearEquiv.rank_eq).symm

/-- **The order part of reader B's rank claim, from OpenAI's frozen `TheoremA`.** -/
theorem rank_order_B (D : CurveData.{0}) (AB : AbelianVariety D.K) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : ℓ ≠ ringChar D.k) (T : ∀ x : D.Place, TateData AB ℓ (Lx D x) (Gx D x) (Gx.toAut D x))
    (F : ∀ x : D.Place, Gx D x) (hF : ∀ x, IsGeomFrob D x (F x)) (emb : ℚ_[ℓ] →+* ℂ) :
    ∃ (r : ℕ) (c : ℝ) (g : ℂ → ℂ), Module.rank ℤ (AP AB D.K) = r ∧ MeromorphicOn g Set.univ ∧
      (∀ s : ℂ, c < s.re → g s = LFun D T F emb s) ∧ meromorphicOrderAt g 1 = (r : ℤ) := by
  have := TheoremA.functionBSD
  have := AB.proper
  have := AB.geomInt
  obtain ⟨G, hG, he, hg⟩ := TheoremA.coverage (k := D.K) AB.X
  have hC := TheoremA.bsd (base D) G hG
  obtain ⟨P, hP, -⟩ := hC.polynomials
  obtain ⟨c, g, hgm, hgE⟩ := FFBSDLRank.exists_continuation (base D) G hG P hP
  refine ⟨BSD.rank (base D) G, c, g, rank_eq G AB he hg hC.mw, hgm, fun s hs => ?_,
    (FFBSDLRank.order_and_leading (base D) G hG P hP g hgm c hgE).1⟩
  exact (hgE s hs).trans (lfun_eq_euler G AB he hg ℓ hG (cast_ne_zero ℓ hℓ) P hP T F hF emb s).symm

/-- **Reader B's rank claim at universe 0, from OpenAI's frozen `TheoremA` and the convergence part alone.** -/
theorem reading_ffbsd_rank_B_of_conv :
    ∀ (D : CurveData.{0}) (A : AbelianVariety D.K) (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ ringChar D.k →
    ∀ (T : ∀ x : D.Place, TateData A ℓ (Lx D x) (Gx D x) (Gx.toAut D x))
      (F : ∀ x : D.Place, Gx D x), (∀ x, IsGeomFrob D x (F x)) →
    ∀ (emb : ℚ_[ℓ] →+* ℂ), (∃ f : ℂ → ℂ, IsContinuation T F emb f) →
    ∃ (r : ℕ) (f : ℂ → ℂ), Module.rank ℤ (AP A D.K) = r ∧ IsContinuation T F emb f ∧
      meromorphicOrderAt f 1 = (r : ℤ) := by
  intro D A ℓ _ hℓ T F hF emb hconv
  exact (FFBSDRankSplit.rank_iff D A ℓ T F emb).mpr ⟨rank_order_B D A ℓ hℓ T F hF emb, hconv⟩

end FFBSDEulerB
