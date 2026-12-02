import Mathlib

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
