import Mathlib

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
