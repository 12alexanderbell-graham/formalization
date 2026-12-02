import Mathlib

/-! Target O, run 2026-12-02T0828Z: readers A, B, C of koebe, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0828Z/O/koebe/A/reading.lean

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

-- ===== reader B: runs/2026-12-02T0828Z/O/koebe/B/reading.lean

open Topology

namespace ReaderB

/-- The Riemann sphere, modelled as the one-point compactification of the complex plane. -/
abbrev Chat : Type := OnePoint ℂ

open scoped OnePoint Classical

/-! ### Local coordinates on the sphere -/

/-- Inverse of the local chart centred at `p`: for `p ≠ ∞` the identity chart `w ↦ w`
(a global chart of `ℂ`), for `p = ∞` the chart `w ↦ 1/w` (with `0 ↦ ∞`). -/
noncomputable def invChart (p : Chat) (w : ℂ) : Chat :=
  if p = ∞ then (if w = 0 then ∞ else ((w⁻¹ : ℂ) : Chat)) else ((w : ℂ) : Chat)

/-- The chart (coordinate) belonging to `p`; only meaningful on `chartDom p`. -/
noncomputable def coord (p : Chat) (x : Chat) : ℂ :=
  if p = ∞ then (if x = ∞ then 0 else (x.getD 0)⁻¹) else (x.getD 0)

/-- The domain of the chart belonging to `p`. -/
def chartDom (p : Chat) : Set Chat :=
  if p = ∞ then {x | x ≠ ((0 : ℂ) : Chat)} else {x | x ≠ ∞}

/-- `f` (a self-map of the sphere, only its values on `Ω` matter) is holomorphic at `p ∈ Ω`:
in the chart at `p` and the chart at `f p` it is complex differentiable at the coordinate of `p`,
and (eventually near it) lands in the chart domain. -/
def HolAt (f : Chat → Chat) (Ω : Set Chat) (p : Chat) : Prop :=
  ∀ᶠ w in 𝓝 (coord p p),
      invChart p w ∈ Ω ∧ f (invChart p w) ∈ chartDom (f p)
    ∧ DifferentiableAt ℂ (fun w' => coord (f p) (f (invChart p w'))) (coord p p)

/-- `f` is holomorphic on `Ω` (this forces `Ω` to be open). -/
def HolOn (f : Chat → Chat) (Ω : Set Chat) : Prop := ∀ p ∈ Ω, HolAt f Ω p

/-- A conformal equivalence from `Ω` onto `Ω'`: a bijection `Ω → Ω'`, holomorphic on `Ω`
(its inverse is then automatically holomorphic, injective holomorphic maps being biholomorphic). -/
def IsConformalEquiv (f : Chat → Chat) (Ω Ω' : Set Chat) : Prop :=
  Set.BijOn f Ω Ω' ∧ HolOn f Ω

/-- `G` and `G'` are conformally equivalent. -/
def ConformallyEquivalent (G G' : Set Chat) : Prop :=
  ∃ f : Chat → Chat, IsConformalEquiv f G G'

/-- A Möbius transformation of the sphere: the action of some `g ∈ GL₂(ℂ)` via Mathlib's
action on `OnePoint ℂ` (`x ↦ (a x + b)/(c x + d)`, correct at `∞` and at the pole). -/
def IsMobius (M : Chat → Chat) : Prop := ∃ g : GL (Fin 2) ℂ, ∀ x, M x = g • x

/-! ### Domains, circle domains -/

/-- A domain: a nonempty connected open set (`IsConnected` includes nonemptiness). -/
def IsDomain (G : Set Chat) : Prop := IsOpen G ∧ IsConnected G

/-- Closed round disk of the form `{z : |z - c| ≤ r}`, `r > 0`, inside `ℂ`. -/
def innerDisk (c : ℂ) (r : ℝ) : Set Chat := {x | ∃ z : ℂ, x = (z : Chat) ∧ dist z c ≤ r}

/-- Complement in the sphere of the open disk `{|z - c| < r}`; contains `∞`. -/
def outerDisk (c : ℂ) (r : ℝ) : Set Chat := {x | x = ∞ ∨ ∃ z : ℂ, x = (z : Chat) ∧ r ≤ dist z c}

/-- Closed half-plane `{z : b ≤ Re (conj a * z)}` together with `∞`. -/
def halfPlane (a : ℂ) (b : ℝ) : Set Chat :=
  {x | x = ∞ ∨ ∃ z : ℂ, x = (z : Chat) ∧ b ≤ (starRingEnd ℂ a * z).re}

/-- A closed round disk in the sphere (nondegenerate: positive radius): a closed disk in `ℂ`, the
complement of an open disk of `ℂ` (with `∞`), or a closed half-plane with `∞`. These are exactly the
images of the closed unit disk under Möbius transformations. -/
def IsClosedRoundDisk (D : Set Chat) : Prop :=
  (∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ D = innerDisk c r) ∨
  (∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ D = outerDisk c r) ∨
  (∃ a : ℂ, a ≠ 0 ∧ ∃ b : ℝ, D = halfPlane a b)

/-- A circle domain: a domain all of whose complementary components (connected components of the
complement) are single points or closed round disks. The complement may be empty. -/
def IsCircleDomain (Ω : Set Chat) : Prop :=
  IsDomain Ω ∧ ∀ x ∈ Ωᶜ,
    connectedComponentIn Ωᶜ x = {x} ∨ IsClosedRoundDisk (connectedComponentIn Ωᶜ x)

/-- A compact set `E` is conformally removable: every homeomorphism of the sphere that is conformal
(holomorphic) on the complement of `E` is Möbius. The orientation-preserving requirement is dropped:
if `Eᶜ ≠ ∅`, a homeomorphism holomorphic on a nonempty open set is automatically orientation
preserving; if `E` is the whole sphere, `E` is non-removable either way (e.g. a nonMöbius
orientation-preserving homeomorphism exists), and also here (any non-Möbius homeo works). -/
def IsConformallyRemovable (E : Set Chat) : Prop :=
  IsCompact E ∧ ∀ h : Chat ≃ₜ Chat, HolOn h (Eᶜ) → IsMobius h

/-- A circle domain is conformally rigid: every conformal equivalence onto another circle domain
is the restriction of a Möbius transformation. -/
def IsConformallyRigid (Ω : Set Chat) : Prop :=
  IsCircleDomain Ω ∧ ∀ Ω' : Set Chat, IsCircleDomain Ω' → ∀ f : Chat → Chat,
    IsConformalEquiv f Ω Ω' → ∃ M : Chat → Chat, IsMobius M ∧ Set.EqOn f M Ω

/-! ### The theorems -/

/-- First paper, Theorem 1.1 (circle-domain uniformization). -/
theorem reading_koebe_thm1_1 (G : Set Chat) (hG : IsOpen G) (hc : IsConnected G) :
    ∃ Ω : Set Chat, IsCircleDomain Ω ∧ ConformallyEquivalent G Ω := sorry

/-- Second paper, Theorem 1.1, first sentence. -/
theorem reading_removable_thm1_1_first (Ω : Set Chat) (hΩ : IsCircleDomain Ω)
    (hrem : IsConformallyRemovable (frontier Ω)) : IsConformallyRigid Ω := sorry

/-- Second paper, Theorem 1.1, second sentence ("more explicitly"). -/
theorem reading_removable_thm1_1_second (Ω Ω' : Set Chat) (hΩ : IsCircleDomain Ω)
    (hΩ' : IsCircleDomain Ω') (hrem : IsConformallyRemovable (frontier Ω))
    (f : Chat → Chat) (hf : IsConformalEquiv f Ω Ω') :
    ∃ M : Chat → Chat, IsMobius M ∧ Set.EqOn f M Ω := sorry

/-
AMBIGUITIES AND CHOICES.
* Sphere: `OnePoint ℂ` (Mathlib's one-point compactification, with its topology); no ChartedSpace
  structure exists in Mathlib for it, so holomorphy is defined by hand through two charts:
  `w ↦ w` on `{≠ ∞}` and `w ↦ 1/w` on `{≠ 0}` (`invChart`, `coord`, `chartDom`). `coord`/`getD 0` are
  total functions with arbitrary junk outside `chartDom`, but `HolAt` only reads them where the
  eventual condition `f (invChart p w) ∈ chartDom (f p)` holds, and `invChart p w` is in the chart image
  for `w` near `coord p p` (at `∞`, `w = 0` is the single point `∞`; the `if w = 0` is only at the
  chart centre).  Note: `coord p p` for `p = ∞` is `0`, `invChart ∞ 0 = ∞`, consistent.
* `HolAt` requires differentiability of the coordinate expression at the single point `coord p p`,
  for every `p ∈ Ω`; that is holomorphy on the open set `Ω` (holomorphic = complex differentiable at
  each point). `HolOn f Ω` implies `Ω` open (eventual membership `invChart p w ∈ Ω`).
* Conformal equivalence: bijection `Ω → Ω'` plus holomorphy of `f` on `Ω`. Inverse holomorphy and
  nonvanishing derivative are automatic for injective holomorphic maps. `f` is a total self-map of the
  sphere; only its restriction to `Ω` matters. No homeomorphism requirement beyond that.
* Möbius: Mathlib's `GL (Fin 2) ℂ` action on `OnePoint ℂ` (handles ∞ and the pole). `IsMobius M` says
  `M = (g • ·)` as a self-map of the whole sphere.
* Domain: open and `IsConnected` (nonempty + preconnected). Theorem 1.1 of paper 1 assumes this.
* Closed round disk: positive radius; three explicit kinds (disk, complement of open disk with ∞,
  closed half-plane with ∞). Points are the separate alternative `= {x}`. Note: a closed disk of
  positive radius in the sphere; the closed complement of an open disk is a closed disk of the sphere.
  The empty set and the whole sphere are not closed round disks here (complement of a circle domain
  may be empty: then there are no components and the condition is vacuous).
* Complementary components: `connectedComponentIn Ωᶜ x` for `x ∈ Ωᶜ` (component of `x` inside the
  subspace `Ωᶜ`, which for a nonempty `Ωᶜ` is the connected component).
* Removability: orientation preservation omitted, see docstring (equivalent). The compactness of `E`
  is part of the definition (the boundary of any set is closed, hence compact in the compact sphere,
  so in `hrem` it is automatic). The map is a self-homeomorphism `Chat ≃ₜ Chat`, holomorphic on `Eᶜ`
  (hence conformal there as injective).
* Rigidity: includes that `Ω` is a circle domain (the text says "a circle domain is conformally
  rigid"). The "arbitrary cardinality of complementary components" requires no extra formalization.
* "Is the restriction of a Möbius M": `Set.EqOn f M Ω` with `M` Möbius.
* Junk-value check: no ℕ subtraction, division, sSup, log, rpow, deriv, integrals, limUnder or
  cardinalities. `x.getD 0` and `(w⁻¹)` at `0` are used only outside chart domains / in the `if w = 0`
  branch guard (`w⁻¹` at `w = 0` is excluded by the `if`; in `coord` the `x⁻¹` for x = ↑0 is outside
  `chartDom ∞` and so is never read). `Set.BijOn` and `connectedComponentIn` are total and exact.
-/

end ReaderB

-- ===== reader C: runs/2026-12-02T0828Z/O/koebe/C/reading.lean

/-!
# Reading C of target O100: Koebe's circle-domain conjecture

Two papers are read: the circle-domain uniformization theorem (paper 1) and the
removability-to-rigidity theorem for circle domains (paper 2). The sphere is the
one-point compactification `OnePoint ℂ`. Conformality at a point is defined through
charts: the identity on ℂ, and inversion `z ↦ 1/z` at ∞.
-/

open Set Filter Topology
open scoped OnePoint
open scoped Classical

namespace ReaderC

noncomputable section

/-- The Riemann sphere, as the one-point compactification of ℂ. -/
abbrev Chat := OnePoint ℂ

/-- Inversion of the sphere: ∞ ↦ 0, 0 ↦ ∞, w ↦ w⁻¹ otherwise. -/
def inv (z : Chat) : Chat :=
  OnePoint.elim z ((0 : ℂ) : Chat)
    (fun w => if w = 0 then (∞ : Chat) else ((w⁻¹ : ℂ) : Chat))

/-- The chart used near a point `p`: inversion at ∞, the identity elsewhere. -/
def chartAt (p : Chat) : Chat → Chat :=
  if p = (∞ : Chat) then inv else id

/-- The coordinate in ℂ of the point `p` in its own chart: ∞ ↦ 0 (the chart at ∞ is
inversion, which sends ∞ to 0), and a finite point `c` ↦ `c`. -/
def coordOf (p : Chat) : ℂ :=
  OnePoint.elim p (0 : ℂ) id

/-- `f : Ĉ → Ĉ` is conformal at `p`: in the charts at `p` and at `f p`, the local
representation is equal, near `coordOf p`, to a complex function `g` that is
complex differentiable at `coordOf p` with nonzero derivative there. -/
def IsConformalAt (f : Chat → Chat) (p : Chat) : Prop :=
  ∃ g : ℂ → ℂ, DifferentiableAt ℂ g (coordOf p) ∧ deriv g (coordOf p) ≠ 0 ∧
    ∀ᶠ w in 𝓝 (coordOf p),
      chartAt (f p) (f (chartAt p ((w : ℂ) : Chat))) = ((g w : ℂ) : Chat)

/-- The Möbius map `z ↦ (a z + b)/(c z + d)` on the sphere, with the value at ∞ and the
pole handled explicitly. -/
def mob (a b c d : ℂ) (z : Chat) : Chat :=
  OnePoint.elim z (if c = 0 then (∞ : Chat) else ((a / c : ℂ) : Chat))
    (fun w => if c * w + d = 0 then (∞ : Chat)
      else (((a * w + b) / (c * w + d) : ℂ) : Chat))

/-- A Möbius transformation of the sphere: `mob a b c d` with `a d - b c ≠ 0`. -/
def IsMobius (M : Chat → Chat) : Prop :=
  ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧ M = mob a b c d

/-- A domain: nonempty, connected, open subset of the sphere. -/
def IsDomain (G : Set Chat) : Prop :=
  G.Nonempty ∧ IsConnected G ∧ IsOpen G

/-- The set of complementary components of `G`: connected components of `Ĉ ∖ G`. -/
def compsOf (G : Set Chat) : Set (Set Chat) :=
  {K | ∃ x ∈ Gᶜ, K = connectedComponentIn Gᶜ x}

/-- Image of a subset of ℂ in the sphere. -/
def ofC (S : Set ℂ) : Set Chat :=
  (fun w : ℂ => (w : Chat)) '' S

/-- A closed round disk in the sphere: (a) a closed Euclidean disk in ℂ with positive
radius; (b) the complement in Ĉ of an open Euclidean disk with positive radius (this
contains ∞); (c) a closed half-plane of ℂ (with boundary line) together with ∞. -/
def IsClosedRoundDisk (D : Set Chat) : Prop :=
  (∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ D = ofC (Metric.closedBall c r)) ∨
  (∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ D = (ofC (Metric.ball c r))ᶜ) ∨
  (∃ u : ℂ, ∃ t : ℝ, u ≠ 0 ∧
    D = insert (∞ : Chat) (ofC {w : ℂ | t ≤ ((starRingEnd ℂ) u * w).re}))

/-- A circle domain: a domain whose complementary components are single points or
closed round disks. -/
def IsCircleDomain (G : Set Chat) : Prop :=
  IsDomain G ∧ ∀ K ∈ compsOf G, (∃ x : Chat, K = {x}) ∨ IsClosedRoundDisk K

/-- Conformal equivalence of `G` onto `G'`: a bijective map `f : G → G'` which is conformal
at every point of `G`, with inverse `g` (on `G'`) which is conformal at every point of `G'`. -/
def ConfEquivalent (G G' : Set Chat) : Prop :=
  ∃ f g : Chat → Chat, BijOn f G G' ∧ InvOn g f G G' ∧
    (∀ p ∈ G, IsConformalAt f p) ∧ (∀ q ∈ G', IsConformalAt g q)

/-- A compact set `E ⊆ Ĉ` is conformally removable: every homeomorphism of the sphere that is
conformal on `Ĉ ∖ E` is Möbius. -/
def IsConformallyRemovable (E : Set Chat) : Prop :=
  IsCompact E ∧
    ∀ h : Chat ≃ₜ Chat, (∀ p ∈ Eᶜ, IsConformalAt h p) → ∃ M, IsMobius M ∧ ∀ z, h z = M z

/-- A circle domain is conformally rigid: every conformal equivalence from it onto another
circle domain is the restriction of a Möbius transformation. -/
def IsConformallyRigid (G : Set Chat) : Prop :=
  IsCircleDomain G ∧
    ∀ G' : Set Chat, IsCircleDomain G' → ∀ f g : Chat → Chat,
      BijOn f G G' → InvOn g f G G' → (∀ p ∈ G, IsConformalAt f p) →
      (∀ q ∈ G', IsConformalAt g q) → ∃ M, IsMobius M ∧ EqOn f M G

/-- Paper 1, Theorem 1.1: every nonempty connected open set of Ĉ is conformally equivalent to
a circle domain. -/
theorem reading_O100_paper1_thm1_1 :
    ∀ G : Set Chat, IsDomain G → ∃ G' : Set Chat, IsCircleDomain G' ∧ ConfEquivalent G G' :=
  sorry

/-- Paper 2, Theorem 1.1, first sentence: a circle domain with conformally removable boundary
is conformally rigid. -/
theorem reading_O100_paper2_thm1_1_sentence1 :
    ∀ G : Set Chat, IsCircleDomain G → IsConformallyRemovable (frontier G) →
      IsConformallyRigid G :=
  sorry

/-- Paper 2, Theorem 1.1, second (explicit) sentence: for circle domains Ω, Ω' with removable
boundary ∂Ω, every conformal equivalence f : Ω → Ω' is the restriction of a Möbius map. -/
theorem reading_O100_paper2_thm1_1_sentence2 :
    ∀ G G' : Set Chat, IsCircleDomain G → IsCircleDomain G' →
      IsConformallyRemovable (frontier G) →
      ∀ f g : Chat → Chat, BijOn f G G' → InvOn g f G G' →
        (∀ p ∈ G, IsConformalAt f p) → (∀ q ∈ G', IsConformalAt g q) →
        ∃ M, IsMobius M ∧ EqOn f M G :=
  sorry

end

end ReaderC

/-
Ambiguities and choices (reader C, O100):

1. Riemann sphere: `OnePoint ℂ` (`Chat`). Points are `(w : Chat)` for w : ℂ or `∞`.
2. Charts: `chartAt p` is inversion `inv` when p = ∞ and the identity otherwise; `inv` sends
   ∞ ↦ 0, 0 ↦ ∞, w ↦ w⁻¹ (junk-free: the zero case is handled by `if`).
3. Conformal at p (`IsConformalAt`): there is g : ℂ → ℂ, complex differentiable at
   `coordOf p`, with `deriv g (coordOf p) ≠ 0`, such that the local representation of f in
   the charts at p and at f p equals g on a neighbourhood of `coordOf p`. This is
   holomorphic with nonzero derivative, hence a local conformal map, hence
   orientation-preserving. `coordOf p` is `p` for finite p and `0` for p = ∞ (this is a
   genuine value, not junk, because inversion sends ∞ to 0). `deriv` is only used together
   with `DifferentiableAt`, so no junk value of `deriv` can satisfy the condition.
   The condition `Ĉ`-valued equality uses `chartAt (f p)` so that values at ∞ are handled.
4. Möbius transformations: `mob a b c d` with `a d - b c ≠ 0`; the value at ∞ is ∞ when
   c = 0 and a/c otherwise; the pole is sent to ∞ by the `if`, so no x/0 junk is used
   for values in the sphere. `IsMobius M` says M equals `mob a b c d` as a function.
5. Domain: nonempty, connected, open (`IsConnected` includes nonempty; both are stated).
6. Complementary components: `compsOf G` is the set of connected components (in Ĉ) of
   Ĉ ∖ G, `connectedComponentIn (Gᶜ) x` for x ∈ Gᶜ. Set-builder ensures no junk.
7. Closed round disks in Ĉ: three explicit families, (a) closed Euclidean disk with radius
   r > 0, (b) complement in Ĉ of an open disk with radius r > 0 (contains ∞), (c) closed
   half-plane `{w | t ≤ Re(conj u · w)}` with u ≠ 0, together with ∞. The three families
   are exactly the spherical closed caps (Möbius images of closed disks). Single points
   are `{x}` with x ∈ Ĉ.
8. Circle domain: a domain whose complementary components (all of them) are points or
   closed round disks; empty complement is allowed (vacuous).
9. Conformal equivalence: `ConfEquivalent G G'` asks for a bijection f : G → G' with a
   two-sided inverse g on G' (`InvOn`), with f conformal at every point of G and g conformal
   at every point of G'. Conformal equivalence of domains is thus bijective and conformal both
   ways.
10. Conformally removable compact E: `IsCompact E` and every homeomorphism `Chat ≃ₜ Chat`
    that is conformal at every point of Eᶜ is the restriction (equal everywhere) of a Möbius
    map. Orientation-preserving is not stated separately: holomorphic local representations
    with nonzero derivative already force orientation preservation on Eᶜ.
11. Conformally rigid circle domain: G is a circle domain and for every circle domain G' and
    every conformal equivalence f : G → G' (with inverse, as in `ConfEquivalent`), f agrees
    on G with a Möbius map. Boundary is `frontier G` (closure minus interior), which is
    closed in the compact sphere, hence compact.
12. Paper 2 sentence 1 is stated with `IsConformallyRigid G`; sentence 2 (the explicit form)
    is stated with the explicit conformal equivalence f and inverse g, the conclusion
    `EqOn f M G` means f = M restricted to Ω.
13. Theorems are `sorry` only in the reading theorems. The excerpt's "domain" is
    "nonempty connected open set", matching item 5.
-/
