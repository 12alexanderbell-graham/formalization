import Mathlib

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
