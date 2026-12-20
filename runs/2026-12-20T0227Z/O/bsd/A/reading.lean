import Mathlib

/-!
# Blind reading A of the Birch and Swinnerton-Dyer conjecture

Source: A. Wiles, "The Birch and Swinnerton-Dyer conjecture" (Clay Mathematics Institute official
problem description), page 2.
-/

namespace ReaderBSDA

open Filter Topology

/-! ## The curve `C : y² = x³ + a x + b` with `a b ∈ ℤ` -/

/-- The discriminant of the cubic `x³ + a x + b` ("We let Δ denote the discriminant of the
cubic"): `-4a³ - 27b²`. -/
def disc (a b : ℤ) : ℤ := -(4 * a ^ 3 + 27 * b ^ 2)

/-- The short Weierstrass curve `y² = x³ + a x + b`, as a Mathlib Weierstrass curve over `ℚ`
(`a₁ = a₂ = a₃ = 0`, `a₄ = a`, `a₆ = b`). -/
def shortCurve (a b : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, a, b⟩

/-- Sanity check: Mathlib's discriminant of the curve is `16` times the discriminant of the cubic,
so `p ∣ 2 Δ_cubic ↔ p ∣ 2 Δ_curve` for every prime `p`. -/
lemma shortCurve_Δ (a b : ℤ) : (shortCurve a b).Δ = 16 * (disc a b : ℚ) := by
  simp only [shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, disc]
  push_cast
  ring

/-- `C(ℚ)`: the rational points of the projective curve, i.e. the affine solutions `(x, y) ∈ ℚ²`
plus the point at infinity (Mathlib's `WeierstrassCurve.Affine.Point`, an `AddCommGroup` with
the point at infinity as `0`). When `disc a b ≠ 0` every affine point is nonsingular, so this is
exactly the set of all rational solutions plus `∞`. -/
abbrev RatPoints (a b : ℤ) : Type := (shortCurve a b).toAffine.Point

/-- The rank of `C(ℚ)`: the cardinal `Module.rank ℤ C(ℚ)` (supremum of the cardinalities of
`ℤ`-linearly independent families). For `C(ℚ) ≃ ℤ^r ⊕ (finite)` this is `r`. It is a cardinal, so
it cannot be a junk `0` if `C(ℚ)` were not finitely generated (Mordell's theorem is not in
Mathlib). -/
noncomputable def rank (a b : ℤ) : Cardinal := Module.rank ℤ (RatPoints a b)

/-- `N_p := #{solutions of y² ≡ x³ + a x + b mod p}`: pairs of residues `0 ≤ x, y < p` (affine
solutions only, no point at infinity, as in the source). -/
def Np (a b : ℤ) (p : ℕ) : ℕ :=
  ((Finset.range p ×ˢ Finset.range p).filter fun xy : ℕ × ℕ =>
    (p : ℤ) ∣ (xy.2 : ℤ) ^ 2 - ((xy.1 : ℤ) ^ 3 + a * xy.1 + b)).card

/-- `a_p := p - N_p`. -/
def ap (a b : ℤ) (p : ℕ) : ℤ := p - Np a b p

/-- The primes kept in the incomplete L-series: `p ∤ 2Δ`. -/
def GoodPrimes (a b : ℤ) : Type := {p : ℕ // p.Prime ∧ ¬ (p : ℤ) ∣ 2 * disc a b}

/-- The Euler factor `(1 - a_p p^{-s} + p^{1-2s})^{-1}`. -/
noncomputable def eulerFactor (a b : ℤ) (p : ℕ) (s : ℂ) : ℂ :=
  (1 - (ap a b p : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s))⁻¹

/-- `Λ` is "the" holomorphic continuation of `L(C, s) = ∏_{p ∤ 2Δ} (1 - a_p p^{-s} + p^{1-2s})^{-1}`:
`Λ` is entire, and for `Re s > 3/2` the Euler product converges (unconditionally, `HasProd`, i.e.
as a genuine limit of finite partial products; no `tprod` junk value) to `Λ s`. -/
def IsContinuation (a b : ℤ) (Λ : ℂ → ℂ) : Prop :=
  Differentiable ℂ Λ ∧
    ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun p : GoodPrimes a b => eulerFactor a b p.1 s) (Λ s)

/-- "The Taylor expansion of `Λ` at `s = 1` has the form `c(s − 1)^r + higher order terms` with
`c ≠ 0`." -/
def TaylorLeading (Λ : ℂ → ℂ) (r : ℕ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
    ∀ᶠ s in 𝓝 (1 : ℂ), Λ s = c * (s - 1) ^ r + (s - 1) ^ (r + 1) * h s

/-- Sanity check: for `Λ` analytic at `1`, `TaylorLeading Λ r` is exactly Mathlib's
`analyticOrderAt Λ 1 = r` (in particular it fails if `Λ` vanishes near `1`, order `⊤`). -/
lemma taylorLeading_iff {Λ : ℂ → ℂ} (hΛ : AnalyticAt ℂ Λ 1) (r : ℕ) :
    TaylorLeading Λ r ↔ analyticOrderAt Λ 1 = r := by
  rw [hΛ.analyticOrderAt_eq_natCast]
  constructor
  · rintro ⟨c, hc, h, hh, hev⟩
    refine ⟨fun s => c + (s - 1) * h s, ?_, by simpa using hc, ?_⟩
    · exact analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hh)
    · filter_upwards [hev] with s hs
      rw [hs, smul_eq_mul]
      ring
  · rintro ⟨g, hg, hg1, hev⟩
    refine ⟨g 1, hg1, dslope g 1, ?_, ?_⟩
    · obtain ⟨p, hp⟩ := hg
      exact hp.has_fpower_series_dslope_fslope.analyticAt
    · filter_upwards [hev] with s hs
      have := sub_smul_dslope g 1 s
      rw [smul_eq_mul] at this
      rw [hs, smul_eq_mul]
      linear_combination (-(s - 1) ^ r) * this

/-! ## The claims -/

/-- **Conjecture (Birch and Swinnerton-Dyer)**, page 2 of the source. For every curve
`y² = x³ + a x + b`, `a b ∈ ℤ`, nonzero discriminant: the incomplete L-series has an entire
continuation, and for every such continuation its Taylor expansion at `s = 1` is
`c (s - 1)^r + …` with `c ≠ 0` and `r = rank C(ℚ)`. -/
theorem reading_bsd_rank (a b : ℤ) (hΔ : disc a b ≠ 0) :
    (∃ Λ : ℂ → ℂ, IsContinuation a b Λ) ∧
      ∀ Λ : ℂ → ℂ, IsContinuation a b Λ →
        ∃ r : ℕ, rank a b = r ∧ TaylorLeading Λ r := sorry

/-- "In particular this conjecture asserts that `L(C, 1) = 0 ⇔ C(ℚ)` is infinite." -/
theorem reading_bsd_weak (a b : ℤ) (hΔ : disc a b ≠ 0) :
    (∃ Λ : ℂ → ℂ, IsContinuation a b Λ) ∧
      ∀ Λ : ℂ → ℂ, IsContinuation a b Λ → (Λ 1 = 0 ↔ Infinite (RatPoints a b)) := sorry

/-! ## General Weierstrass models (item 3) -/

/-- `N_p` for an integral general Weierstrass model
`y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆` (affine solutions mod `p`). -/
def NpW (W : WeierstrassCurve ℤ) (p : ℕ) : ℕ :=
  ((Finset.range p ×ˢ Finset.range p).filter fun xy : ℕ × ℕ =>
    (p : ℤ) ∣ ((xy.2 : ℤ) ^ 2 + W.a₁ * xy.1 * xy.2 + W.a₃ * xy.2) -
      ((xy.1 : ℤ) ^ 3 + W.a₂ * xy.1 ^ 2 + W.a₄ * xy.1 + W.a₆)).card

def apW (W : WeierstrassCurve ℤ) (p : ℕ) : ℤ := p - NpW W p

/-- Primes kept: `p ∤ 2Δ` with `Δ` Mathlib's discriminant of the integral model. -/
def GoodPrimesW (W : WeierstrassCurve ℤ) : Type := {p : ℕ // p.Prime ∧ ¬ (p : ℤ) ∣ 2 * W.Δ}

noncomputable def eulerFactorW (W : WeierstrassCurve ℤ) (p : ℕ) (s : ℂ) : ℂ :=
  (1 - (apW W p : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s))⁻¹

def IsContinuationW (W : WeierstrassCurve ℤ) (Λ : ℂ → ℂ) : Prop :=
  Differentiable ℂ Λ ∧
    ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun p : GoodPrimesW W => eulerFactorW W p.1 s) (Λ s)

/-- BSD for every elliptic curve `E` over `ℚ` in general Weierstrass form (`aᵢ ∈ ℚ`, `Δ ≠ 0`),
with `L` built from any integral model `W` of `E` (`W` over `ℤ` with `φ • E = W ⊗ ℚ` for an
admissible change of variables `φ` over `ℚ`; every `E` has one, e.g. a minimal model), and with
the rank of `E(ℚ)` itself. -/
theorem reading_bsd_minimal_model (E : WeierstrassCurve ℚ) (hE : E.Δ ≠ 0)
    (W : WeierstrassCurve ℤ) (φ : WeierstrassCurve.VariableChange ℚ)
    (hW : φ • E = W.baseChange ℚ) :
    (∃ Λ : ℂ → ℂ, IsContinuationW W Λ) ∧
      ∀ Λ : ℂ → ℂ, IsContinuationW W Λ →
        ∃ r : ℕ, Module.rank ℤ E.toAffine.Point = r ∧ TaylorLeading Λ r := sorry

end ReaderBSDA

/-!
## Choices, ambiguities, and what the source leaves open

* **Quantifier over curves.** Item 1/2 quantify over all `a b : ℤ` with `disc a b ≠ 0`, where
  `disc a b = -4a³ - 27b²` is the discriminant of the cubic (the source: "We let Δ denote the
  discriminant of the cubic"). Mathlib's curve discriminant of `y² = x³ + ax + b` is
  `16·disc` (`shortCurve_Δ`, proved), so the hypothesis and the set of omitted primes `p ∣ 2Δ`
  are the same whichever Δ is used (2 is omitted anyway). The source quantifies over "elliptic
  curves over ℚ", each of which has such a model; I read the conjecture as holding for every such
  model (item 3 checks the model question).

* **C(ℚ).** Mathlib's `WeierstrassCurve.Affine.Point` of the curve over `ℚ`: point at infinity plus
  nonsingular affine solutions; with `Δ ≠ 0` all affine solutions are nonsingular. Group law is
  Mathlib's `AddCommGroup` (identity = ∞), as the source's "natural structure as an abelian group".

* **Rank.** `Module.rank ℤ C(ℚ) : Cardinal`, required to equal a natural number `r`. For
  `C(ℚ) ≃ ℤ^r ⊕ C(ℚ)_tors` (source's Mordell theorem) this is `r`. Mordell–Weil is NOT in Mathlib
  (only ingredients: `GroupTheory/Descent`, finiteness of torsion via heights); with `finrank` a
  non-finitely-generated group would have junk rank 0, whereas the cardinal rank of a group of
  infinite rank is `≥ ℵ₀ ≠ r`, so no junk is possible. (Equivalent alternatives:
  `finrank ℚ (ℚ ⊗[ℤ] C(ℚ))`, or `r` with `C(ℚ) ≃+ (Fin r → ℤ) × T`, `T` finite.) The claim
  therefore also implicitly asserts the rank is finite (true by Mordell).

* **N_p.** Affine solutions only: pairs `(x, y)` with `0 ≤ x, y < p` and
  `p ∣ y² - (x³ + ax + b)`, a decidable `Finset.card` (no point at infinity, as the source says).
  `a_p = p - N_p ∈ ℤ`.

* **L(C, s).** Euler factors `(1 - a_p p^{-s} + p^{1-2s})⁻¹` with complex powers `cpow`, product
  over primes `p` with `¬ p ∣ 2Δ` (the subtype `GoodPrimes`). Convergence is stated with
  `HasProd` (unconditional convergence of finite partial products to the value), not `tprod`, so
  no junk value 1 can enter. For `Re s > 3/2` the product converges absolutely (Hasse bound) and
  the factors' inverses are nonzero (`|a_p p^{-s}| + |p^{1-2s}| < 2/p + 1/p² < 1` for `p ≥ 3`), so
  the `⁻¹` has no junk either, and the limit is nonzero.

* **Continuation.** Mathlib has none, so the claim states both: (i) there EXISTS an entire `Λ`
  (`Differentiable ℂ Λ`) agreeing with the Euler product on `Re s > 3/2` (the theorem of
  Wiles, Taylor–Wiles, BCDT; true, so it does not falsify the claim; it prevents vacuity), and
  (ii) EVERY such `Λ` has the stated Taylor expansion at 1. By the identity theorem two entire
  functions agreeing on the open half-plane coincide on `ℂ`, so (ii) is about a single function;
  using entire functions (not merely analytic near the half-plane) gives uniqueness at `s = 1`.
  Λ cannot be identically zero (the product is nonzero for `Re s > 3/2`), and in any case
  `TaylorLeading` demands `c ≠ 0`, so the zero function (order ⊤) would make the claim false,
  not trivially true.

* **Order of vanishing.** Stated literally: `∃ c ≠ 0, ∃ h analytic at 1, Λ s = c(s-1)^r +
  (s-1)^{r+1} h s` near 1. Proved equivalent (`taylorLeading_iff`) to Mathlib's
  `analyticOrderAt Λ 1 = r` (`ℕ∞`-valued, `⊤` for a function vanishing near 1).

* **Weak form (item 2).** `Λ 1 = 0 ↔ Infinite C(ℚ)` with the same existence-plus-every
  continuation framing. "L(C,1)" is the value of the continuation (1 is outside `Re s > 3/2`).
  The source says the conjecture "asserts" this; it follows from item 1 plus "rank 0 ↔ finite",
  which needs Mordell (finite torsion is in Mathlib, finite generation is not), so I state it as
  its own claim.

* **Item 3 (general models).** Quantifies over every `E : WeierstrassCurve ℚ` with `Δ ≠ 0`, every
  integral model `W : WeierstrassCurve ℤ` with `φ • E = W ⊗ ℚ` for some admissible change of
  variables `φ` over `ℚ` (exists for every `E`: scale by `u`; in particular a minimal model), `L`
  from `W` (general-equation `N_p`, primes `p ∤ 2Δ_W`), rank of `E(ℚ)` itself. The name says
  "minimal model" but I allow every integral model; this is a strengthening in form only. Does it
  differ from item 1? Mathematically no: different integral models of the same curve give
  incomplete L-series differing by finitely many Euler factors, at primes good for one model and
  omitted for the other, and for good `p` the factors agree (`a_p` is an isomorphism invariant for
  good reduction). Each such factor at `s = 1` equals `(1 - a_p/p + 1/p)⁻¹ = p / (N_p + 1)`,
  finite and nonzero (`N_p + 1 ≥ 1`), and is analytic and nonzero near `s = 1`, so the order of
  vanishing at 1 (and whether `L(C,1) = 0`) is model-independent; the rank is an isomorphism
  invariant. So item 1, item 3 and the "for every model" reading are equivalent, given standard
  facts not in Mathlib (any `p ∣ u` in a rescaling `y² = x³ + u⁴ax + u⁶b` gets dropped, which is
  exactly such a finite change).

* **Left open by the source.** The source does not say in which sense the Euler product
  "converges" (I take unconditional = absolute in this region, `HasProd`), nor fix the model
  (handled above), nor say whether "rank" means the cardinal or the `r` of the decomposition (equal
  given Mordell). The refined conjecture (Remark 1, `L*`, Ш, regulator, periods) is not part of
  the claims.
-/
