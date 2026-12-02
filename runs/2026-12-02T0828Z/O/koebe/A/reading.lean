import Mathlib

/-!
# Blind reading A: O100, circle domains (two papers)

First paper: every domain in the Riemann sphere is conformally equivalent to a circle
domain (Koebe's circle-domain conjecture).
Second paper: a circle domain with conformally removable boundary is conformally rigid.

The Riemann sphere is Mathlib's one-point compactification `OnePoint ℂ` with its
one-point-compactification topology (homeomorphic to the round sphere). Holomorphy on
the sphere is defined by hand through the two standard charts: the identity near finite
points and the inversion `z ↦ z⁻¹` (swapping `0` and `∞`) near `∞`.
-/

namespace ReaderA

open OnePoint Set Topology

noncomputable section

open scoped Classical

/-- The Riemann sphere `Ĉ = ℂ ∪ {∞}`. -/
abbrev Sphere : Type := OnePoint ℂ

/-- The inversion `z ↦ 1/z` of the sphere, with `0 ↦ ∞` and `∞ ↦ 0`. It is an involution. -/
def sphereInv : Sphere → Sphere
  | ∞ => ((0 : ℂ) : Sphere)
  | (z : ℂ) => if z = 0 then ∞ else ((z⁻¹ : ℂ) : Sphere)

/-- The chart used at a point `p`: the identity if `p` is finite, the inversion if `p = ∞`.
In both cases `chartAt' p p` is a finite point, and the chart is its own inverse. -/
def chartAt' (p : Sphere) : Sphere → Sphere :=
  if p = ∞ then sphereInv else id

/-- The complex coordinate of a finite point. (The value `0` at `∞` is never used in an
essential way: `coord` is only evaluated, inside `HolomorphicAt`, on a neighbourhood of a
finite point, where all values are finite.) -/
def coord : Sphere → ℂ
  | ∞ => 0
  | (z : ℂ) => z

/-- `f` is holomorphic (complex differentiable in the Riemann-sphere charts) at `p`:
`f` is continuous at `p`, and the local expression
`w ↦ chart_{f p} (f (chart_p⁻¹ w))` is complex differentiable at `chart_p p`.
This covers `p = ∞` and `f p = ∞` (a pole) uniformly. -/
def HolomorphicAt (f : Sphere → Sphere) (p : Sphere) : Prop :=
  ContinuousAt f p ∧
    DifferentiableAt ℂ
      (fun w : ℂ => coord (chartAt' (f p) (f (chartAt' p (w : Sphere)))))
      (coord (chartAt' p p))

/-- Holomorphic at every point of `U` (used for open `U`). -/
def HolomorphicOn (f : Sphere → Sphere) (U : Set Sphere) : Prop :=
  ∀ p ∈ U, HolomorphicAt f p

/-- A domain: a nonempty connected open set (`IsConnected` includes nonemptiness). -/
def IsDomain (G : Set Sphere) : Prop :=
  IsOpen G ∧ IsConnected G

/-- The complementary components of `G`: the connected components of `Ĉ \ G`. -/
def complementaryComponents (G : Set Sphere) : Set (Set Sphere) :=
  {K | ∃ x ∈ Gᶜ, K = connectedComponentIn Gᶜ x}

/-- A closed round disk of the sphere: either a closed Euclidean disk `{|z - c| ≤ r}`,
or the closure in `Ĉ` of the exterior of a disk, `{|z - c| ≥ r} ∪ {∞}`, or a closed
half-plane `{Re (z * conj u) ≥ s} ∪ {∞}` together with `∞` (radius always positive). -/
def IsClosedRoundDisk (D : Set Sphere) : Prop :=
  (∃ c : ℂ, ∃ r : ℝ, 0 < r ∧
      D = (fun z : ℂ => (z : Sphere)) '' Metric.closedBall c r) ∨
  (∃ c : ℂ, ∃ r : ℝ, 0 < r ∧
      D = insert ∞ ((fun z : ℂ => (z : Sphere)) '' {z : ℂ | r ≤ dist z c})) ∨
  (∃ u : ℂ, ∃ s : ℝ, u ≠ 0 ∧
      D = insert ∞ ((fun z : ℂ => (z : Sphere)) '' {z : ℂ | s ≤ (z * starRingEnd ℂ u).re}))

/-- A circle domain: a domain whose complementary components are closed round disks or
single points (the complement may be empty). -/
def IsCircleDomain (Ω : Set Sphere) : Prop :=
  IsDomain Ω ∧
    ∀ K ∈ complementaryComponents Ω, IsClosedRoundDisk K ∨ ∃ p : Sphere, K = {p}

/-- The Möbius map `z ↦ (a z + b)/(c z + d)` extended to the sphere:
`-d/c ↦ ∞` and `∞ ↦ a/c` when `c ≠ 0`; `∞ ↦ ∞` when `c = 0`. -/
def mobius (a b c d : ℂ) : Sphere → Sphere
  | ∞ => if c = 0 then ∞ else ((a / c : ℂ) : Sphere)
  | (z : ℂ) =>
      if c * z + d = 0 then ∞ else (((a * z + b) / (c * z + d) : ℂ) : Sphere)

/-- A Möbius transformation: `mobius a b c d` with `a d - b c ≠ 0`. -/
def IsMobius (M : Sphere → Sphere) : Prop :=
  ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧ M = mobius a b c d

/-- `f` is a conformal equivalence from `G` onto `G'`: a bijection `G → G'` that is
holomorphic on `G` (its inverse is then automatically holomorphic). Values of `f` off `G`
are irrelevant. -/
def IsConformalEquiv (f : Sphere → Sphere) (G G' : Set Sphere) : Prop :=
  HolomorphicOn f G ∧ BijOn f G G'

/-- `G` and `G'` are conformally equivalent. -/
def ConformallyEquivalent (G G' : Set Sphere) : Prop :=
  ∃ f : Sphere → Sphere, IsConformalEquiv f G G'

/-- A compact set `E ⊆ Ĉ` is conformally removable if every homeomorphism of the sphere
that is conformal on `Ĉ \ E` is Möbius. (The text says "orientation-preserving
homeomorphism"; see the comment block below for why this qualifier is dropped.) -/
def ConformallyRemovable (E : Set Sphere) : Prop :=
  IsCompact E ∧ ∀ h : Sphere ≃ₜ Sphere, HolomorphicOn h Eᶜ → IsMobius h

/-- A circle domain is conformally rigid if every conformal equivalence from it onto
another circle domain is the restriction of a Möbius transformation. -/
def IsConformallyRigid (Ω : Set Sphere) : Prop :=
  IsCircleDomain Ω ∧
    ∀ (Ω' : Set Sphere) (f : Sphere → Sphere), IsCircleDomain Ω' →
      IsConformalEquiv f Ω Ω' → ∃ M : Sphere → Sphere, IsMobius M ∧ EqOn f M Ω

/-- First paper, Theorem 1.1 (circle-domain uniformization): every nonempty connected open
set `G ⊆ Ĉ` is conformally equivalent to a circle domain. -/
theorem reading_koebe_thm_1_1 (G : Set Sphere) (hGo : IsOpen G) (hGc : IsConnected G) :
    ∃ Ω : Set Sphere, IsCircleDomain Ω ∧ ConformallyEquivalent G Ω := sorry

/-- Second paper, Theorem 1.1, first sentence: every circle domain with conformally
removable boundary is conformally rigid. -/
theorem reading_rigidity_thm_1_1_first (Ω : Set Sphere) (hΩ : IsCircleDomain Ω)
    (hrem : ConformallyRemovable (frontier Ω)) :
    IsConformallyRigid Ω := sorry

/-- Second paper, Theorem 1.1, second sentence: if `Ω, Ω'` are circle domains, `∂Ω` is
conformally removable and `f : Ω → Ω'` is a conformal equivalence, then `f = M|_Ω` for a
Möbius transformation `M`. -/
theorem reading_rigidity_thm_1_1_second (Ω Ω' : Set Sphere) (f : Sphere → Sphere)
    (hΩ : IsCircleDomain Ω) (hΩ' : IsCircleDomain Ω')
    (hrem : ConformallyRemovable (frontier Ω)) (hf : IsConformalEquiv f Ω Ω') :
    ∃ M : Sphere → Sphere, IsMobius M ∧ EqOn f M Ω := sorry

end

end ReaderA

/-
Ambiguities and choices (reader A).

* Riemann sphere. `OnePoint ℂ` (abbreviated `Sphere`) with Mathlib's one-point
  compactification topology. There is no complex-manifold structure on it in Mathlib, so
  holomorphy is defined by hand via the two charts (identity near finite points, the
  inversion `z ↦ 1/z` near `∞`). `HolomorphicAt f p` asks for continuity of `f` at `p`
  (so that the local expression lives in a chart near `f p`) and complex
  differentiability of the local expression at the (finite) image of `p`. Since both
  conditions only depend on the germ of `f` at `p`, the junk value `coord ∞ = 0` is never
  used: near `chart_p p` all values `chart_{f p} (f (chart_p w))` are finite points.

* Conformal map / conformal equivalence. "Conformal" is read as holomorphic and injective.
  A conformal equivalence `G → G'` is a function `Sphere → Sphere` that is holomorphic at
  every point of `G` and is a bijection of `G` onto `G'` (`BijOn`). The inverse being
  holomorphic is a standard consequence and is not added. Values off `G` are irrelevant
  (`HolomorphicAt` at points of the open set `G` only sees the germ there; rigidity is
  stated as `EqOn f M Ω`).

* Möbius transformations: `(a z + b)/(c z + d)` with `a d - b c ≠ 0`, extended to the
  sphere by `-d/c ↦ ∞`, `∞ ↦ a/c` (if `c ≠ 0`) or `∞ ↦ ∞` (if `c = 0`). The `if` tests
  avoid the junk `x / 0 = 0`. Only orientation-preserving (complex-linear-fractional) maps
  are Möbius; anti-Möbius maps are excluded.

* Domain: `IsOpen G ∧ IsConnected G` (Mathlib's `IsConnected` includes nonemptiness).
  `G ⊂ Ĉ` is read as `⊆`; `G = Ĉ` is allowed (it is a circle domain with empty
  complement, as the second paper explicitly allows).

* Complementary components: the sets `connectedComponentIn Gᶜ x` for `x ∉ G`. If `Gᶜ` is
  empty there are none, and the circle-domain condition is vacuous.

* Closed round disk in the sphere: one of (i) a closed Euclidean disk
  `{z : |z - c| ≤ r}` with `r > 0`; (ii) the closed exterior `{z : |z - c| ≥ r} ∪ {∞}`
  with `r > 0` (the complement of an open disk); (iii) a closed half-plane
  `{z : Re (z * conj u) ≥ s} ∪ {∞}` with `u ≠ 0` (a disk through `∞`). These are exactly
  the closed spherical caps. Degenerate radius is excluded because points are a separate
  alternative ("closed round disks or single points").

* Conformally removable. The text says "every orientation-preserving homeomorphism of the
  sphere that is conformal on Ĉ \ E is Möbius". Mathlib has no notion of orientation of
  a sphere homeomorphism, so the qualifier is dropped. This gives an equivalent
  definition: if `E ≠ Ĉ`, then `Ĉ \ E` is a nonempty open set and any homeomorphism of
  the sphere that is conformal there preserves orientation; if `E = Ĉ`, both versions
  say every (orientation-preserving) homeomorphism is Möbius, which is false, so `Ĉ` is
  not removable under either. "Conformal on Ĉ \ E" for a homeomorphism is read as
  `HolomorphicOn h Eᶜ` (injectivity is automatic). Compactness of `E` is part of the
  definition. The boundary `∂Ω` is `frontier Ω` in the sphere, which is compact.

* Conformally rigid: defined for circle domains (the definition includes
  `IsCircleDomain Ω`), quantifying over all circle domains `Ω'` and all conformal
  equivalences `f : Ω → Ω'`; "restriction of a Möbius transformation" is `EqOn f M Ω`.

* Second paper Theorem 1.1 is given as two theorems: the first sentence with the defined
  predicates, the second sentence unfolded with explicit `Ω, Ω', f`.

* Junk values: no division by zero (guarded by `if`), no sSup/sInf, no limits, no
  cardinalities ("arbitrary cardinality of the complementary component set" needs no
  formal counterpart: the statements quantify over all circle domains).
-/
