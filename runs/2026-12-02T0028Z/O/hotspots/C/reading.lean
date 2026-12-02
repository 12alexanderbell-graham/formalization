import Mathlib

/-!
# Reader C, target O77: strict hot spots on smooth simply connected planar domains

Source: `hotspots/sources/excerpts.tex`, introduction (eq. mu, Theorem thm:main).
The plane is `ℝ × ℝ` with the standard Euclidean structure written out by hand.
-/

open MeasureTheory
open scoped ContDiff

namespace ReaderC

/-- `g = (g1, g2)` is a weak gradient of `v` on `Ω`: `v`, `g1`, `g2` are square integrable on `Ω`
and `∫_Ω v ∂_i φ = - ∫_Ω g_i φ` for every smooth `φ` with compact support contained in `Ω`. -/
def HasWeakGrad (Ω : Set (ℝ × ℝ)) (v g1 g2 : ℝ × ℝ → ℝ) : Prop :=
  MemLp v 2 (volume.restrict Ω) ∧ MemLp g1 2 (volume.restrict Ω) ∧
  MemLp g2 2 (volume.restrict Ω) ∧
  ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x in Ω, v x * fderiv ℝ φ x (1, 0)) = -(∫ x in Ω, g1 x * φ x) ∧
    (∫ x in Ω, v x * fderiv ℝ φ x (0, 1)) = -(∫ x in Ω, g2 x * φ x)

/-- `v ∈ H¹(Ω)`: `v` admits a weak gradient in `L²(Ω)`. -/
def IsH1 (Ω : Set (ℝ × ℝ)) (v : ℝ × ℝ → ℝ) : Prop :=
  ∃ g1 g2 : ℝ × ℝ → ℝ, HasWeakGrad Ω v g1 g2

/-- `∂Ω` is `C^∞`: near every boundary point, `Ω` is the region below the graph of a `C^∞`
function in some Euclidean orthonormal coordinate system `(s, t)` with `s = ⟨x - p, u⟩`,
`t = ⟨x - p, u⊥⟩`, `u⊥ = (-u.2, u.1)`. -/
def SmoothBdry (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ frontier Ω, ∃ (u : ℝ × ℝ) (f : ℝ → ℝ) (r : ℝ), 0 < r ∧ u.1 ^ 2 + u.2 ^ 2 = 1 ∧
    ContDiff ℝ ∞ f ∧
    ∀ x : ℝ × ℝ, (x.1 - p.1) ^ 2 + (x.2 - p.2) ^ 2 < r ^ 2 →
      (x ∈ Ω ↔ (x.1 - p.1) * u.1 + (x.2 - p.2) * u.2 <
        f ((x.1 - p.1) * (-u.2) + (x.2 - p.2) * u.1))

/-- The set of Rayleigh quotients in eq. (1): over `0 ≠ v ∈ H¹(Ω)` with `∫_Ω v = 0`, of
`∫_Ω |∇v|² / ∫_Ω v²`, where `(g1, g2)` is a weak gradient of `v`. -/
def muSet (Ω : Set (ℝ × ℝ)) : Set ℝ :=
  {q | ∃ v g1 g2 : ℝ × ℝ → ℝ, HasWeakGrad Ω v g1 g2 ∧ ¬ (v =ᵐ[volume.restrict Ω] 0) ∧
    (∫ x in Ω, v x) = 0 ∧
    q = (∫ x in Ω, (g1 x ^ 2 + g2 x ^ 2)) / (∫ x in Ω, v x ^ 2)}

/-- The real Neumann eigenspace for the value `μ`: `u ∈ H¹(Ω)` with
`∫_Ω ∇u · ∇φ = μ ∫_Ω u φ` for every `φ ∈ H¹(Ω)` (weak Neumann eigenfunctions). -/
def NeumannEigSpace (Ω : Set (ℝ × ℝ)) (μ : ℝ) : Set (ℝ × ℝ → ℝ) :=
  {u | IsH1 Ω u ∧ ∃ g1 g2 : ℝ × ℝ → ℝ, HasWeakGrad Ω u g1 g2 ∧
    ∀ φ g1' g2' : ℝ × ℝ → ℝ, HasWeakGrad Ω φ g1' g2' →
      (∫ x in Ω, (g1 x * g1' x + g2 x * g2' x)) = μ * (∫ x in Ω, u x * φ x)}

/-- Theorem 1.1 of O77 for every nonempty bounded simply connected open `Ω` with smooth boundary,
and every `μ` that is the infimum of the Rayleigh quotients (eq. (mu)). -/
theorem reading_hotspots (Ω : Set (ℝ × ℝ)) (hΩne : Ω.Nonempty) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩsc : SimplyConnectedSpace Ω) (hΩs : SmoothBdry Ω)
    (μ : ℝ) (hμ : IsGLB (muSet Ω) μ) :
    ∀ u ∈ NeumannEigSpace Ω μ, ¬ (u =ᵐ[volume.restrict Ω] 0) →
      ∃ w : ℝ × ℝ → ℝ,
        -- representative continuous up to the boundary and smooth inside
        ContinuousOn w (closure Ω) ∧ ContDiffOn ℝ ∞ w Ω ∧
        (w =ᵐ[volume.restrict Ω] u) ∧
        -- the classical gradient is the weak gradient almost everywhere
        (∀ g1 g2 : ℝ × ℝ → ℝ, HasWeakGrad Ω u g1 g2 →
          ∀ᵐ x ∂(volume.restrict Ω),
            g1 x = fderiv ℝ w x (1, 0) ∧ g2 x = fderiv ℝ w x (0, 1)) ∧
        -- first display: nonvanishing gradient in the interior
        (∀ x ∈ Ω, fderiv ℝ w x ≠ 0) ∧
        -- second display: strict hot spots, with min and max over the boundary attained
        (∀ x ∈ Ω, ∃ ymin ∈ frontier Ω, ∃ ymax ∈ frontier Ω,
          (∀ y ∈ frontier Ω, w ymin ≤ w y ∧ w y ≤ w ymax) ∧
          w ymin < w x ∧ w x < w ymax) := sorry

/-
Comment block: ambiguities and choices.

1. Sobolev space. No usable Mathlib counterpart for `H¹(Ω)` on a planar domain is available.
   I define `H¹(Ω)` directly: `v` in `L²(Ω)` with a weak gradient `(g1, g2)` in `L²(Ω)`, where the
   weak derivative identity is tested against `C_c^∞` functions with support in `Ω` (the
   standard definition of `W^{1,2}(Ω)`, with `H¹(Ω) = W^{1,2}(Ω)`; no boundary condition is imposed). Elements are functions
   `ℝ × ℝ → ℝ`, identified up to a.e. equality through the predicates; the "nonzero element"
   condition is `¬ (v =ᵐ[volume.restrict Ω] 0)`.
2. Weak gradient. Weak gradients are unique a.e., so the existential in `IsH1`, `NeumannEigSpace`
   and `muSet` does not change the meaning. The gradient in `Ω` uses `fderiv ℝ φ x (1, 0)` and
   `fderiv ℝ φ x (0, 1)` as the partial derivatives.
3. Smooth boundary. Encoded as the local-graph condition (`SmoothBdry`) with `C^∞` graph
   function `f` in an orthonormal frame `(u, u⊥)`. This is the standard definition for a planar
   open set. It is a choice; the text does not define smooth boundary.
4. Simply connected. Mathlib's `SimplyConnectedSpace Ω` for the subtype `↥Ω`. Nonempty, open,
   bounded are the separate hypotheses `hΩne`, `hΩo`, `hΩb`. Simple connectivity implies connectedness,
   which the text notes.
5. The infimum eq. (mu). I write it as `IsGLB (muSet Ω) μ` rather than `sInf`, to avoid the
   junk value of `sInf` on an empty set. The set is nonempty for these domains (H¹ has
   nonzero mean-zero functions) and bounded below by 0, so `IsGLB` determines `μ` uniquely; I did not
   prove this existence fact. The theorem is therefore stated for every `μ` satisfying `IsGLB`.
6. Division junk. In `muSet` the denominator `∫_Ω v²` is positive for `v` not a.e. zero, so
   the quotient is never `x / 0`. Integrals of `L²` functions over the bounded `Ω` are finite, so
   no `∫` of a non-integrable function arises.
7. Eigenspace. Neumann weak eigenfunctions: `u ∈ H¹(Ω)` such that for all `φ ∈ H¹(Ω)`,
   `∫ ∇u·∇φ = μ ∫ u φ`. The set includes `0`; the theorem excludes `0` by the hypothesis `¬ (u =ᵐ 0)`.
   Since `μ > 0` is the first positive eigenvalue, the eigenspace has mean zero automatically.
8. Pointwise gradient. `u ∈ V` is an a.e.-class. The theorem asserts the existence of a
   representative `w` that is `C^∞` in `Ω` and continuous on `closure Ω` (the regularity the text
   takes for granted for smooth `∂Ω`), and that its classical gradient is the weak gradient a.e.
   The first display is `fderiv ℝ w x ≠ 0` (nonvanishing gradient), which is the gradient not
   vanishing in the usual sense.
9. Boundary min and max. Attained because `frontier Ω` is compact (closed and bounded) and `w` is
   continuous on `closure Ω`. I write them as existentials with the defining inequalities,
   so no `sInf` or `sSup` is used.
10. The second display `min < u(x) < max` is strict in both directions, as in the text.
11. The statement is `:= sorry` as required.
-/

end ReaderC
