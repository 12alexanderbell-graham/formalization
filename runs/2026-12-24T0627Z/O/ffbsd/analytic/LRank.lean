import Closure.FFBSDHalf
import OAI.AlgebraicGeometry.FunctionFieldBSD.Assembly.BirchSwinnertonDyer

/-!
# O176 FunctionFieldBSD: order and leading term of ANY continuation, from OpenAI's frozen `TheoremA`

Run 2026-12-24T0627Z. OpenAI's `BSD.Claim` gives, for the unique family of local polynomials `P`, a rational
continuation `lValue num den` that agrees with the Euler product `∏' v, (atShift v.q (P v) s)⁻¹` on SOME half-plane
(`BSD.Continuation`), and its leading term at `s = 1` (`BSD.Leading`, order `BSD.rank`). With `FFBSDHalf.transfer`:

* `order_and_leading`: every `f` meromorphic on `ℂ` that agrees with OpenAI's Euler product on ANY half-plane
  `c' < Re s` (the readers use `c' = 3/2`) has `meromorphicOrderAt f 1 = rank A(K)`, and `f s / (s - 1)^r` tends to
  OpenAI's `formula` for every dual, height, regulator and Néron model;
* `exists_continuation`: such an `f` exists for SOME half-plane (OpenAI's `lValue`).

What it does not give: an `f` agreeing with the Euler product on `3/2 < Re s` (the readers' `IsContinuation`), which
needs the product to converge there (Weil's bounds); `TheoremA` states no half-plane.
-/

open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.NumberTheory.Transcendence CategoryTheory _root_.AlgebraicGeometry Filter Topology

noncomputable section

namespace FFBSDLRank

/-- OpenAI's Euler product (Lean's `tprod`: junk where it is not multipliable). -/
def euler (B : Base) (P : B.V → Polynomial ℚ) (s : ℂ) : ℂ :=
  ∏' v : B.V, (BSD.atShift v.q (P v) s)⁻¹

theorem lValue_meromorphic (B : Base) (num den : Polynomial ℚ) :
    MeromorphicOn (BSD.lValue B num den) Set.univ :=
  FFBSDHalf.meromorphicOn_ratExp (num.map (algebraMap ℚ ℂ)) (den.map (algebraMap ℚ ℂ))
    (Real.log B.q : ℂ)

theorem lValue_eq_euler {B : Base} {P : B.V → Polynomial ℚ} {num den : Polynomial ℚ}
    (h : BSD.Continuation B P num den) :
    ∃ c : ℝ, ∀ s : ℂ, c < s.re → BSD.lValue B num den s = euler B P s := by
  obtain ⟨_, c, hc⟩ := h
  exact ⟨c, fun s hs => ((hc s hs).2.2.2.tprod_eq).symm⟩

/-- **From OpenAI's frozen `TheoremA`: order and leading term of every continuation, from any half-plane.** -/
theorem order_and_leading (B : Base) (A : AGp (Sp B.K)) (hA : A.AbVar)
    (P : B.V → Polynomial ℚ) (hP : BSD.LocalPolynomials B A P)
    (f : ℂ → ℂ) (hf : MeromorphicOn f Set.univ) (c' : ℝ)
    (hEf : ∀ s : ℂ, c' < s.re → f s = euler B P s) :
    meromorphicOrderAt f 1 = (BSD.rank B A : ℤ) ∧
      ∀ (D : AGp (Sp B.K)) (bie : A.Bi D), A.IsDual D bie →
      ∀ h, IsHeight B A D bie h → ∀ reg : ℝ, BSD.Regulator B A D h reg →
      ∀ 𝒜 : NeronModel B.η.hom A,
        Tendsto (fun s => f s / (s - 1) ^ (BSD.rank B A)) (𝓝[≠] 1)
          (𝓝 (BSD.formula B A D 𝒜 reg : ℂ)) := by
  have := TheoremA.functionBSD
  have hC := TheoremA.bsd B A hA
  obtain ⟨num, den, hcont⟩ := hC.rational P hP
  obtain ⟨c, hc⟩ := lValue_eq_euler hcont
  have key : ∀ (D : AGp (Sp B.K)) (bie : A.Bi D), A.IsDual D bie →
      ∀ h, IsHeight B A D bie h → ∀ reg : ℝ, BSD.Regulator B A D h reg →
      ∀ 𝒜 : NeronModel B.η.hom A,
        meromorphicOrderAt f 1 = (BSD.rank B A : ℤ) ∧
        Tendsto (fun s => f s / (s - 1) ^ (BSD.rank B A)) (𝓝[≠] 1)
          (𝓝 (BSD.formula B A D 𝒜 reg : ℂ)) := by
    intro D bie hD h hh reg hreg 𝒜
    have hL := hC.leading D bie hD h hh reg hreg P hP num den hcont 𝒜
    exact FFBSDHalf.transfer (lValue_meromorphic B num den) hc hf hEf hL.1 hL.2
  obtain ⟨D, bie, hD⟩ := hC.dual
  have hH := hC.heights D bie hD
  obtain ⟨h, hh, -⟩ := hH.height
  obtain ⟨reg, hreg, -⟩ := hH.regulator h hh
  obtain ⟨𝒜⟩ := hC.neron
  exact ⟨(key D bie hD h hh reg hreg 𝒜).1,
    fun D bie hD h hh reg hreg 𝒜 => (key D bie hD h hh reg hreg 𝒜).2⟩

/-- A continuation from SOME half-plane exists (OpenAI's `lValue`). -/
theorem exists_continuation (B : Base) (A : AGp (Sp B.K)) (hA : A.AbVar)
    (P : B.V → Polynomial ℚ) (hP : BSD.LocalPolynomials B A P) :
    ∃ (c : ℝ) (f : ℂ → ℂ), MeromorphicOn f Set.univ ∧ ∀ s : ℂ, c < s.re → f s = euler B P s := by
  have := TheoremA.functionBSD
  obtain ⟨num, den, hcont⟩ := (TheoremA.bsd B A hA).rational P hP
  obtain ⟨c, hc⟩ := lValue_eq_euler hcont
  exact ⟨c, _, lValue_meromorphic B num den, hc⟩

end FFBSDLRank
