import Mathlib

/-! Target O, run 2026-12-02T0028Z: readers A, B, C of hotspots, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0028Z/O/hotspots/A/reading.lean

/-!
# Blind reading A of O77: strict hot spots on smooth simply connected planar domains

The first positive Neumann eigenvalue `μ` (as the infimum of the Rayleigh quotient), the real
Neumann eigenspace `V`, and Theorem 1.1 (both displays).
-/

namespace ReaderA

open MeasureTheory
open scoped ContDiff

/-- The plane `ℝ²`, with its Euclidean inner product and Lebesgue measure. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- `C^∞` boundary: near each boundary point `p`, `Ω` is the sublevel set `{φ < 0}` of a smooth
defining function `φ` whose differential does not vanish on `{φ = 0}`. -/
def HasSmoothBoundary (Ω : Set E2) : Prop :=
  ∀ p ∈ frontier Ω, ∃ U : Set E2, IsOpen U ∧ p ∈ U ∧
    ∃ φ : E2 → ℝ, ContDiff ℝ ∞ φ ∧ (∀ y ∈ U, y ∈ Ω ↔ φ y < 0) ∧
      ∀ y ∈ U, φ y = 0 → fderiv ℝ φ y ≠ 0

/-- `g` is a weak gradient of `v` on `Ω`: for every smooth test function `φ` compactly supported
in `Ω` and each coordinate `i`, `∫_Ω v ∂ᵢφ = - ∫_Ω gᵢ φ`. -/
def HasWeakGradient (Ω : Set E2) (v : E2 → ℝ) (g : E2 → E2) : Prop :=
  ∀ φ : E2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ i : Fin 2,
      ∫ y in Ω, v y * fderiv ℝ φ y (EuclideanSpace.single i 1) = - ∫ y in Ω, g y i * φ y

/-- `v ∈ H¹(Ω)` with weak gradient `g`: `v ∈ L²(Ω)`, `g ∈ L²(Ω; ℝ²)`, and `g` is a weak gradient
of `v` on `Ω`. -/
def IsH1With (Ω : Set E2) (v : E2 → ℝ) (g : E2 → E2) : Prop :=
  MemLp v 2 (volume.restrict Ω) ∧ MemLp g 2 (volume.restrict Ω) ∧ HasWeakGradient Ω v g

/-- The set of Rayleigh quotients `∫_Ω |∇v|² / ∫_Ω |v|²` over `0 ≠ v ∈ H¹(Ω)` with
`∫_Ω v = 0` (real-valued `v`). -/
def rayleighSet (Ω : Set E2) : Set ℝ :=
  {r | ∃ (v : E2 → ℝ) (g : E2 → E2), IsH1With Ω v g ∧ ¬ (v =ᵐ[volume.restrict Ω] 0) ∧
    ∫ y in Ω, v y = 0 ∧ r = (∫ y in Ω, ‖g y‖ ^ 2) / ∫ y in Ω, v y ^ 2}

/-- Eq. (1): `μ = μ₁(Ω)`, the infimum of the Rayleigh quotients. -/
noncomputable def mu (Ω : Set E2) : ℝ := sInf (rayleighSet Ω)

/-- Every Rayleigh quotient is nonnegative, so the set is bounded below (no junk from an
unbounded-below set). -/
lemma rayleighSet_bddBelow (Ω : Set E2) : BddBelow (rayleighSet Ω) := by
  refine ⟨0, ?_⟩
  rintro r ⟨v, g, -, -, -, rfl⟩
  exact div_nonneg (integral_nonneg fun _ => by positivity)
    (integral_nonneg fun _ => by positivity)

/-- The real Neumann eigenspace `V` for `μ`: real `u ∈ H¹(Ω)` (with weak gradient `g`) such that
`∫_Ω ∇u · ∇w = μ ∫_Ω u w` for every `w ∈ H¹(Ω)` (weak form of `-Δu = μu`, `∂ₙu = 0`). -/
def neumannEigenspace (Ω : Set E2) : Set (E2 → ℝ) :=
  {u | ∃ g : E2 → E2, IsH1With Ω u g ∧
    ∀ (w : E2 → ℝ) (h : E2 → E2), IsH1With Ω w h →
      ∫ y in Ω, inner ℝ (g y) (h y) = mu Ω * ∫ y in Ω, u y * w y}

/-- Theorem 1.1. For every nonempty bounded simply connected open `Ω ⊆ ℝ²` with `C^∞` boundary and
every `0 ≠ u ∈ V` (nonzero as an element of `L²(Ω)`), the continuous representative `ũ` of `u`
(smooth in `Ω`, continuous up to the boundary) has `∇ũ(x) ≠ 0` for `x ∈ Ω`, and
`min_{∂Ω} ũ < ũ(x) < max_{∂Ω} ũ`, the min and max being attained on `∂Ω`. -/
theorem reading_main (Ω : Set E2) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    (hopen : IsOpen Ω) (hsc : SimplyConnectedSpace Ω) (hsmooth : HasSmoothBoundary Ω)
    (u : E2 → ℝ) (hu : u ∈ neumannEigenspace Ω) (hu0 : ¬ (u =ᵐ[volume.restrict Ω] 0)) :
    ∃ ũ : E2 → ℝ, ũ =ᵐ[volume.restrict Ω] u ∧ ContDiffOn ℝ ∞ ũ Ω ∧
      ContinuousOn ũ (closure Ω) ∧
      (∀ x ∈ Ω, fderiv ℝ ũ x ≠ 0) ∧
      (∀ x ∈ Ω,
        (∃ y ∈ frontier Ω, IsMinOn ũ (frontier Ω) y ∧ ũ y < ũ x) ∧
        (∃ y ∈ frontier Ω, IsMaxOn ũ (frontier Ω) y ∧ ũ x < ũ y)) := sorry

end ReaderA

/-
Ambiguities and choices (reader A).

* Ambient plane. `ℝ²` is `EuclideanSpace ℝ (Fin 2)` with Lebesgue measure `volume`; `|∇v|` is the
  Euclidean norm of the gradient vector.
* Hypotheses on `Ω`. Nonempty, `Bornology.IsBounded`, `IsOpen`, Mathlib's `SimplyConnectedSpace`
  on the subtype `Ω` (path connected with trivial fundamental groupoid, so connectedness, which
  the text notes, is included), and `C^∞` boundary.
* `C^∞` boundary (no Mathlib counterpart): defined myself via local defining functions. For each
  `p ∈ ∂Ω` there are an open `U ∋ p` and `φ ∈ C^∞(ℝ²)` (`ContDiff ℝ ∞`, with `∞` the smooth level,
  not the analytic level `ω`) with `Ω ∩ U = {φ < 0} ∩ U` and `dφ ≠ 0` on `{φ = 0} ∩ U`. Then
  `∂Ω ∩ U = {φ = 0} ∩ U` and `Ω` lies on one side of its boundary. `fderiv` is genuine here since
  `φ` is smooth everywhere.
* Sobolev space `H¹(Ω)` (no usable Mathlib counterpart): defined via weak derivatives. A real
  function `v` is in `H¹(Ω)` with weak gradient `g : ℝ² → ℝ²` when `v ∈ L²(Ω)`, `g ∈ L²(Ω)`, and
  for all `C^∞` test functions `φ` with compact support inside `Ω`, `∫_Ω v ∂ᵢφ = -∫_Ω gᵢ φ` for
  `i = 0, 1`. The integrands there are integrable (`v ∈ L²(Ω) ⊆ L¹_loc`, `∂ᵢφ` and `φ` are bounded
  with compact support in `Ω`), so the Bochner integrals are not junk. Elements are functions,
  and "`v ≠ 0`" in `H¹` is read as "not almost everywhere zero on `Ω`".
* Real versus complex `v` in eq. (1). The text writes `|v|²`; I take real-valued `v` (the
  eigenspace is explicitly real, and the infimum over complex `v` is the same number since the
  quotient splits over real and imaginary parts).
* Junk values in eq. (1). For `v` in the set, `v` is not a.e. zero on `Ω`, so `∫_Ω v² > 0` and
  the quotient is not a division by zero. `v ∈ L²(Ω)` on the bounded `Ω` gives `v ∈ L¹(Ω)`, so
  `∫_Ω v` is genuine, and `g ∈ L²` makes `∫_Ω ‖g‖²` genuine. The quotient does not depend on the
  choice of weak gradient (unique a.e. on `Ω`). The set is bounded below by `0` (proved, lemma
  `rayleighSet_bddBelow`), and it is nonempty for nonempty open `Ω` (a smooth bump minus its
  mean lies in it), so `sInf` is the genuine infimum.
* Real Neumann eigenspace `V` for `μ`: the weak formulation, i.e. real `u ∈ H¹(Ω)` with
  `∫_Ω ∇u · ∇w = μ ∫_Ω u w` for all real `w ∈ H¹(Ω)`. It contains `0` (the theorem excludes it).
  All integrands are integrable (products of `L²` functions on `Ω`).
* Pointwise statements. Elements of `V` are only defined almost everywhere, while the theorem
  speaks of `∇u(x)` and `u(y)` for `y ∈ ∂Ω`. I read `u` as its continuous representative, which
  by elliptic regularity is smooth in `Ω` and continuous on the closure. The conclusion is an
  existential: some `ũ` equal to `u` a.e. on `Ω`, `C^∞` on `Ω`, continuous on `closure Ω`, with
  the two displays. Since `Ω` is open and Lebesgue measure charges nonempty open sets, such a
  `ũ` is unique on `Ω`, and its values on `∂Ω ⊆ closure Ω` are then determined by continuity, so
  the existential is not a weakening. This existential also asserts the regularity that the text
  takes for granted.
* `∇ũ(x) ≠ 0` is written `fderiv ℝ ũ x ≠ 0` (the gradient vanishes iff the differential does).
  `ũ` is smooth on the open set `Ω`, hence differentiable at `x`, so `fderiv` is genuine.
* Second display. `min`/`max` over `∂Ω` are not written with `sInf`/`sSup`; instead I assert that
  the minimum and maximum over `∂Ω = frontier Ω` are attained at some boundary points `y`
  (`IsMinOn` / `IsMaxOn`) and compare strictly with `ũ(x)`. This is literally the display, with
  the attainment (true: `∂Ω` is compact and nonempty, `ũ` continuous on it) made explicit.
* The theorem is stated for every `Ω` satisfying the hypotheses and every nonzero `u ∈ V`.
-/

-- ===== reader B: runs/2026-12-02T0028Z/O/hotspots/B/reading.lean

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace ReaderB

/-- The plane `ℝ²`. -/
abbrev P := EuclideanSpace ℝ (Fin 2)

/-- Smooth test functions with compact support inside `Ω`. -/
def IsTestFn (Ω : Set P) (φ : P → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `(u, g)` is an `H¹(Ω)` pair: `u ∈ L²(Ω)` and `g : Ω → ℝ²` is its weak gradient, with
components in `L²(Ω)`; i.e. `∫_Ω u ∂ᵢφ = -∫_Ω gᵢ φ` for every smooth compactly supported `φ`. -/
def IsH1Pair (Ω : Set P) (u : P → ℝ) (g : P → P) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧ (∀ i, MemLp (fun x => g x i) 2 (volume.restrict Ω)) ∧
  ∀ φ, IsTestFn Ω φ → ∀ i : Fin 2,
    ∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) = - ∫ x in Ω, g x i * φ x

/-- `u ∈ H¹(Ω)` (as a function, not a class). -/
def InH1 (Ω : Set P) (u : P → ℝ) : Prop := ∃ g, IsH1Pair Ω u g

/-- The set of Rayleigh quotients of eq. (1): `u ∈ H¹`, `u ≠ 0` in `L²`, `∫u = 0`. -/
def rayleighSet (Ω : Set P) : Set ℝ :=
  {r | ∃ (u : P → ℝ) (g : P → P), IsH1Pair Ω u g ∧ ∫ x in Ω, u x = 0 ∧ 0 < ∫ x in Ω, (u x)^2 ∧
    r = (∫ x in Ω, ‖g x‖^2) / (∫ x in Ω, (u x)^2)}

/-- `μ₁(Ω)` of eq. (1), the infimum.  (Used only through `IsGLB (rayleighSet Ω) μ`, below,
so that no `sInf` junk can occur.) -/
noncomputable def mu (Ω : Set P) : ℝ := sInf (rayleighSet Ω)

/-- The real Neumann eigenspace for `μ`: `u ∈ H¹` with
`∫ ∇u·∇v = μ ∫ u v` for all `v ∈ H¹`. -/
def NeumannEigenspace (Ω : Set P) (μ : ℝ) : Set (P → ℝ) :=
  {u | ∃ g, IsH1Pair Ω u g ∧ ∀ (v : P → ℝ) (h : P → P), IsH1Pair Ω v h →
    ∫ x in Ω, ⟪g x, h x⟫ = μ * ∫ x in Ω, u x * v x}

/-- `C^∞` boundary: locally `Ω` is the sublevel set `{φ < 0}` of a smooth function with
nowhere-vanishing differential. -/
def SmoothBoundary (Ω : Set P) : Prop :=
  ∀ p ∈ frontier Ω, ∃ U : Set P, IsOpen U ∧ p ∈ U ∧ ∃ φ : P → ℝ, ContDiff ℝ ∞ φ ∧
    (∀ x ∈ U, fderiv ℝ φ x ≠ 0) ∧ ∀ x ∈ U, (x ∈ Ω ↔ φ x < 0)

/-- Theorem 1.1, both displays.  The eigenfunction `u` (an `H¹` class) has a representative `f`
smooth in `Ω` and continuous on `closure Ω`; for it, `∇f ≠ 0` in `Ω` and strict inequalities
between boundary min and max. -/
theorem readingHotSpots (Ω : Set P) (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hbdd : Bornology.IsBounded Ω) (hsc : SimplyConnectedSpace Ω) (hsm : SmoothBoundary Ω)
    (μ : ℝ) (hμ : IsGLB (rayleighSet Ω) μ)
    (u : P → ℝ) (hu : u ∈ NeumannEigenspace Ω μ) (hu0 : 0 < ∫ x in Ω, (u x)^2) :
    ∃ f : P → ℝ, ContDiffOn ℝ ∞ f Ω ∧ ContinuousOn f (closure Ω) ∧
      f =ᵐ[volume.restrict Ω] u ∧
      (∀ x ∈ Ω, fderiv ℝ f x ≠ 0) ∧
      ∃ yMin ∈ frontier Ω, ∃ yMax ∈ frontier Ω,
        (∀ y ∈ frontier Ω, f yMin ≤ f y ∧ f y ≤ f yMax) ∧
        ∀ x ∈ Ω, f yMin < f x ∧ f x < f yMax := sorry

end ReaderB

/-!
Comments (reader B, hotspots).

Mathlib has no usable Sobolev space `H¹(Ω)` on a domain, nor Neumann eigenfunctions, so I defined
them from the text.
* `H¹(Ω)`: `IsH1Pair Ω u g`: `u` and the components of `g` in `L²(Ω)` (`MemLp … 2` for the restricted
  Lebesgue measure) and the weak-gradient identity against all `C_c^∞(Ω)` test functions
  (`ContDiff ℝ ∞`, compact support, `tsupport ⊆ Ω`). `g` is the weak gradient (unique a.e.). Functions
  are not quotiented by a.e. equality; the quantities used are all invariant under it.
* Eq. (1): the Rayleigh quotient set `rayleighSet Ω`, with the side conditions of the text:
  `∫u = 0` (integrable since `u ∈ L²` on a bounded set, so no junk integral) and `u ≠ 0` expressed
  as `0 < ∫u²` (hence the quotient never divides by 0; all integrands are `L¹` by the `L²` membership).
  `mu Ω := sInf …` is the text's `μ`, but the theorem uses `IsGLB (rayleighSet Ω) μ` instead, so
  there is no `sInf` of empty/unbounded set junk (the set is bounded below by 0, and nonempty for a
  nonempty domain, but I did not need to prove that). `mu` is thus a convenience definition only
  (where the set is nonempty & bounded below, `IsGLB (rayleighSet Ω) (mu Ω)`).
* Eigenspace `V`: all `u ∈ H¹` (including 0) with `∫∇u·∇v = μ∫uv` for all `v ∈ H¹`: the weak (variational)
  Neumann formulation, real-valued. Nonzero means `0 < ∫u²`.
* Simply connected: Mathlib's `SimplyConnectedSpace` of the subtype `Ω` (path connected + trivial
  fundamental groupoid), which includes connectedness, as the text says.
* Smooth boundary: my own local-defining-function definition (`SmoothBoundary`): near each boundary
  point there is a smooth `φ` with nonvanishing derivative and `Ω ∩ U = {φ < 0} ∩ U`.
  This is the usual meaning of a `C^∞` boundary; the text does not define it.
* Pointwise statements: `∇u(x)` and `u(y)` for `y ∈ ∂Ω` need a representative. By elliptic regularity
  an eigenfunction has a representative smooth in `Ω` and continuous up to the boundary; I state that
  as part of the conclusion (`∃ f`, smooth on `Ω`, continuous on `closure Ω`, a.e. equal to `u`), so
  this is not assumed. (Such `f` is unique on `closure Ω`.) The gradient is `fderiv ℝ f x`, which is
  the true derivative since `f` is smooth on the open set `Ω` (no non-differentiability junk).
* The min and max over `∂Ω`: stated by existence of points `yMin, yMax ∈ frontier Ω` realising them,
  not with `sInf`/`sSup`. Then `f yMin < f x < f yMax` is display (2). The frontier is nonempty and
  compact for bounded nonempty open `Ω`, so the claim is meaningful.
* The theorem fixes `μ` with `IsGLB (rayleighSet Ω) μ` (unique), the first positive Neumann eigenvalue.
  Whether `μ` is attained or positive is not assumed.
* The ambient plane is `EuclideanSpace ℝ (Fin 2)`; `|∇v|²` is `‖g x‖^2`; test-function derivatives
  are `fderiv` along the standard basis vectors.
-/

-- ===== reader C: runs/2026-12-02T0028Z/O/hotspots/C/reading.lean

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
