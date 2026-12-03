import Mathlib

/-!
Blind reading C of O140: global uniqueness for the smooth isotropic elasticity inverse problem.

Space: `E3 = EuclideanSpace ℝ (Fin 3)`, coefficients `λ μ : E3 → ℝ`, vector fields `VecField = Fin 3 → E3 → ℝ`.
Sobolev and trace notions are defined below from scratch (Mathlib has none of them here). All integrals
are over `Ω` with `volume`; integrands are integrable under the stated hypotheses (see comments).
Choices and ambiguities are listed in the comment block after the code.
-/

namespace ReaderC

open MeasureTheory Filter Topology
open scoped ENNReal

/-- Euclidean space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A (real) vector field on `ℝ³`, as its three component functions. -/
abbrev VecField := Fin 3 → E3 → ℝ

/-- A bounded connected open set with smooth boundary: at every boundary point there is a neighbourhood
`U` and a `C^∞` function `g` on `ℝ³` whose derivative does not vanish on `U`, with `Ω ∩ U = {g < 0} ∩ U`.
This is the local defining-function form of the smooth boundary, equivalent to local flattening of the boundary
by the implicit function theorem. -/
def SmoothBdd (Ω : Set E3) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧
    ∀ p ∈ frontier Ω, ∃ U ∈ 𝓝 p, ∃ g : E3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ x ∈ U, fderiv ℝ g x ≠ 0) ∧ ∀ x ∈ U, (x ∈ Ω ↔ g x < 0)

/-- `λ` is the restriction to `closure Ω` of a `C^∞` function on `ℝ³` (one of the choices in the excerpt's `C^∞(Ω̄)`). -/
def SmoothOnClosure (Ω : Set E3) (f : E3 → ℝ) : Prop :=
  ∃ F : E3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ x ∈ closure Ω, f x = F x

/-- Admissible moduli: smooth on `Ω̄`, `μ > 0` and `3λ + 2μ > 0` on `Ω̄` (eq:energy-positivity). -/
def Admissible (Ω : Set E3) (lam mu : E3 → ℝ) : Prop :=
  SmoothOnClosure Ω lam ∧ SmoothOnClosure Ω mu ∧
    (∀ x ∈ closure Ω, 0 < mu x) ∧ (∀ x ∈ closure Ω, 0 < 3 * lam x + 2 * mu x)

/-- Partial derivative `∂_i φ(x)` of a scalar function (classical `fderiv`; junk only where `φ` is not differentiable,
which never happens for the smooth test functions used here). -/
noncomputable def partialD (i : Fin 3) (φ : E3 → ℝ) (x : E3) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- `G` is a weak gradient of `u` on `Ω`: each `G k i` is in `L²(Ω)` and, for every smooth compactly supported `φ`
on `ℝ³`, `∫_Ω u_k ∂_i φ = - ∫_Ω G_{k,i} φ`. Here `G k i = ∂_i u_k` in the weak sense. -/
def HasWeakGrad (Ω : Set E3) (u : VecField) (G : Fin 3 → Fin 3 → E3 → ℝ) : Prop :=
  (∀ k, MemLp (u k) 2 (volume.restrict Ω)) ∧
    (∀ k i, MemLp (G k i) 2 (volume.restrict Ω)) ∧
    ∀ (k i : Fin 3) (φ : E3 → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x in Ω, u k x * partialD i φ x = -∫ x in Ω, G k i x * φ x

/-- `H¹(Ω; ℝ³)`: vector fields with a weak gradient (the weak-derivative definition, equivalent to the
closure of smooth jets in the H¹ norm for smooth bounded `Ω`). Membership is `∃ G`, and the weak gradient
itself is never chosen: all statements quantify over `G`. -/
def H1 (Ω : Set E3) : Set VecField :=
  {u | ∃ G : Fin 3 → Fin 3 → E3 → ℝ, HasWeakGrad Ω u G}

/-- The symmetric gradient `e(u)_{ij} = (G_{ij} + G_{ji}) / 2` of the weak gradient matrix `G`. -/
noncomputable def strainG (G : Fin 3 → Fin 3 → E3 → ℝ) (i j : Fin 3) (x : E3) : ℝ :=
  (G i j x + G j i x) / 2

/-- `div u = Σ_k ∂_k u_k`. -/
noncomputable def divG (G : Fin 3 → Fin 3 → E3 → ℝ) (x : E3) : ℝ :=
  ∑ k, G k k x

/-- The integrand of the energy pairing, `λ div u div v + 2μ e(u):e(v)` with `A:B = tr(Aᵀ B) = Σ A_{ij} B_{ij}`. -/
noncomputable def bil (lam mu : E3 → ℝ) (Gu Gv : Fin 3 → Fin 3 → E3 → ℝ) (x : E3) : ℝ :=
  lam x * divG Gu x * divG Gv x +
    2 * mu x * ∑ i, ∑ j, strainG Gu i j x * strainG Gv i j x

/-- Test fields: smooth, compactly supported in `Ω`. -/
def TestVec (Ω : Set E3) (φ : VecField) : Prop :=
  ∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k) ∧ HasCompactSupport (φ k) ∧ tsupport (φ k) ⊆ Ω

/-- Gradient matrix of a smooth vector field: `(∇φ)_{k,i} = ∂_i φ_k`. -/
noncomputable def gradOf (φ : VecField) : Fin 3 → Fin 3 → E3 → ℝ :=
  fun k i => partialD i (φ k)

/-- `u` is a weak solution of `L_{λ,μ} u = 0` in `Ω` with weak gradient `G`:
`u ∈ H¹` with gradient `G`, and `∫_Ω [λ div u div φ + 2μ e(u):e(φ)] = 0` for all test fields `φ` in `Ω`. -/
def IsWeakSol (Ω : Set E3) (lam mu : E3 → ℝ) (u : VecField) (G : Fin 3 → Fin 3 → E3 → ℝ) : Prop :=
  HasWeakGrad Ω u G ∧
    ∀ φ : VecField, TestVec Ω φ → ∫ x in Ω, bil lam mu G (gradOf φ) x = 0

/-- `f` is the trace of `u` (with weak gradient `G`) on `∂Ω`: there are `C^∞` fields `w n` on `ℝ³` with
`w n → u` in `H¹(Ω)` and `w n|∂Ω → f` in `L²(∂Ω)`, where `∂Ω` is measured by the surface measure
`Measure.hausdorffMeasure 2` (for smooth boundaries this is the surface measure). This is the standard
density definition of the trace; it is single-valued by the trace theorem (not proved here). -/
def IsTrace (Ω : Set E3) (u : VecField) (G : Fin 3 → Fin 3 → E3 → ℝ) (f : E3 → Fin 3 → ℝ) : Prop :=
  ∃ w : ℕ → VecField,
    (∀ n k, ContDiff ℝ (⊤ : ℕ∞) (w n k)) ∧
    Tendsto (fun n => ∫⁻ x in Ω, ∑ k, (edist (w n k x) (u k x) ^ 2 +
        ∑ i, edist (partialD i (w n k) x) (G k i x) ^ 2)) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫⁻ x in frontier Ω, (∑ k, edist (w n k x) (f x k) ^ 2)
        ∂(Measure.hausdorffMeasure 2)) atTop (𝓝 0)

/-- `H^{1/2}(∂Ω; ℝ³)`, the trace space: boundary data that are traces of some `H¹` field.
This is `H¹` modulo `H¹₀ = {u : IsTrace u 0}`, identified through the trace. -/
def TraceSpace (Ω : Set E3) : Set (E3 → Fin 3 → ℝ) :=
  {f | ∃ (u : VecField) (G : Fin 3 → Fin 3 → E3 → ℝ), HasWeakGrad Ω u G ∧ IsTrace Ω u G f}

/-- The displacement-to-traction relation of eq:physical-dn, relationally: `r = ⟨Λ f, g⟩` holds when there is a
weak solution `u` with trace `f` and, for every `H¹` field `v` with trace `g`, the energy pairing of `u` and `v`
equals `r`. No `Classical.choose` is used; `Λ` is a relation with values in `ℝ`. -/
def DNRel (Ω : Set E3) (lam mu : E3 → ℝ) (f g : E3 → Fin 3 → ℝ) (r : ℝ) : Prop :=
  ∃ (u : VecField) (G : Fin 3 → Fin 3 → E3 → ℝ), IsWeakSol Ω lam mu u G ∧ IsTrace Ω u G f ∧
    ∀ (v : VecField) (Gv : Fin 3 → Fin 3 → E3 → ℝ), HasWeakGrad Ω v Gv → IsTrace Ω v Gv g →
      r = ∫ x in Ω, bil lam mu G Gv x

/-- Theorem thm:main: if the displacement-to-traction maps agree, `Λ_{λ₁,μ₁} = Λ_{λ₂,μ₂}`, as bilinear forms
on `H^{1/2} × H^{1/2}` (equivalently as maps into the dual), then `λ₁ = λ₂` and `μ₁ = μ₂` throughout `Ω`. -/
theorem reading_main (Ω : Set E3) (hΩ : SmoothBdd Ω)
    (lam₁ mu₁ lam₂ mu₂ : E3 → ℝ)
    (h₁ : Admissible Ω lam₁ mu₁) (h₂ : Admissible Ω lam₂ mu₂)
    (hΛ : ∀ f ∈ TraceSpace Ω, ∀ g ∈ TraceSpace Ω, ∀ r : ℝ,
      DNRel Ω lam₁ mu₁ f g r ↔ DNRel Ω lam₂ mu₂ f g r) :
    ∀ x ∈ Ω, lam₁ x = lam₂ x ∧ mu₁ x = mu₂ x := sorry

/-- For each boundary datum `f` in the trace space there is a unique weak solution `u_f` with trace `f`,
in the sense that solutions agree almost everywhere. Read as the excerpt's claim under eq:energy-positivity. -/
theorem reading_unique_solution (Ω : Set E3) (hΩ : SmoothBdd Ω)
    (lam mu : E3 → ℝ) (h : Admissible Ω lam mu) (f : E3 → Fin 3 → ℝ) (hf : f ∈ TraceSpace Ω) :
    ∃ u : VecField, (∃ G : Fin 3 → Fin 3 → E3 → ℝ, IsWeakSol Ω lam mu u G ∧ IsTrace Ω u G f) ∧
      ∀ v : VecField, (∃ G : Fin 3 → Fin 3 → E3 → ℝ, IsWeakSol Ω lam mu v G ∧ IsTrace Ω v G f) →
        ∀ k, v k =ᵐ[volume.restrict Ω] u k := sorry

/-- The abstract's sentence: both real smooth Lamé moduli are determined by the full static displacement-to-traction
map on every bounded connected smooth domain in `ℝ³`, provided `μ > 0` and `3λ + 2μ > 0` on the closure. -/
theorem reading_abstract :
    ∀ Ω : Set E3, SmoothBdd Ω →
      ∀ lam₁ mu₁ lam₂ mu₂ : E3 → ℝ, Admissible Ω lam₁ mu₁ → Admissible Ω lam₂ mu₂ →
        (∀ f ∈ TraceSpace Ω, ∀ g ∈ TraceSpace Ω, ∀ r : ℝ,
          DNRel Ω lam₁ mu₁ f g r ↔ DNRel Ω lam₂ mu₂ f g r) →
        ∀ x ∈ Ω, lam₁ x = lam₂ x ∧ mu₁ x = mu₂ x := sorry

/-
Ambiguities and choices (reading C, O140):
1. Domain: `Ω` is an open, bounded, connected subset of `ℝ³` with smooth boundary. Mathlib has no smooth-boundary
   predicate, so `SmoothBdd` uses local defining functions: at each boundary point `p` a neighbourhood `U` and a
   `C^∞` function `g` on `ℝ³` with nonvanishing derivative on `U` and `Ω ∩ U = {g < 0} ∩ U`. This is the usual
   notion (equivalent to flattening charts by the implicit function theorem). Connectedness is `IsConnected Ω`.
2. Coefficients: `SmoothOnClosure Ω f` means `f` agrees on `closure Ω` with a `C^∞` function on `ℝ³`
   (restrictions of smooth functions on a neighbourhood of Ω̄, the first choice offered). Values of `λ, μ` off
   `closure Ω` are irrelevant. Positivity `μ > 0`, `3λ + 2μ > 0` is on `closure Ω`.
3. Sobolev space: `H1 Ω` is the set of vector fields `u` with a weak gradient `G`, where `HasWeakGrad` requires
   `u_k, G_{k,i}` in `L²(Ω)` and the weak derivative identity for all smooth compactly supported scalar test
   functions. The integrals are integrable: `u_k, G_{ki}` are `L²`, hence `L¹`, on bounded `Ω`, and the test
   functions are bounded. The weak gradient is never chosen: `H1` is an `∃ G` predicate and the statements quantify over `G`.
   This is the weak-derivative definition, not the closure of smooth jets. The two are equivalent for smooth bounded Ω;
   the equivalence is not proved here.
4. Trace: `IsTrace Ω u G f` is the density definition: smooth fields `w n` on `ℝ³` converge to `u` in `H¹(Ω)` and their
   boundary restrictions converge to `f` in `L²(∂Ω)` for the surface measure `Measure.hausdorffMeasure 2` restricted to
   `frontier Ω`. Surface measure is the 2-dimensional Hausdorff measure, which equals the surface measure for smooth
   boundaries. The trace is not a function defined on `H¹` in Lean: the relation `IsTrace` is the graph of the
   trace, and its single-valuedness is a theorem of the trace theory that is not asserted here.
5. H^{1/2}: `TraceSpace Ω = {f | ∃ u ∈ H¹ with trace f}`, the image of the trace. `H¹₀` is `{u | IsTrace u 0}`, not
   used in the statements. `H^{-1/2}` is not defined; the Dirichlet-to-Neumann map is the relation `DNRel`, which
   takes values in `ℝ` through the energy pairing, i.e. as a bilinear form on `H^{1/2} × H^{1/2}`.
   Equality `Λ₁ = Λ₂` is read as equality of these forms, `DNRel₁ f g r ↔ DNRel₂ f g r` for all `f, g` and `r`.
   Pairing with all `g` determines the functional `⟨Λ f, ·⟩`, which is how the dual element is identified.
6. Strain, stress, div: `strainG G i j x = (G i j x + G j i x)/2` is `e(u)`, `divG G x = Σ_k G k k x`,
   and the stress `σ(u) = λ div u I + 2μ e(u)` enters the weak form through `bil`, which is `σ(u):∇φ` with
   `A:B = Σ A_{ij} B_{ij}`. The weak equation `div σ(u) = 0` is tested against compactly supported smooth fields
   in `Ω` (the H¹₀ closure is handled by density, which is not formalised here).
7. Weak solution and existence/uniqueness: `IsWeakSol` is a predicate, so no `Classical.choose` of an unproved
   existence is used. `DNRel` uses `∃ u` for the solution, and `reading_unique_solution` is the excerpt's claim
   that for each `f` there is a unique solution, stated as existence plus a.e. uniqueness. It is a claim to be read,
   with no proof assumed in the statements.
8. Pairing: `DNRel`'s value is `∫_Ω bil λ μ G Gv` (eq:physical-dn). Integrability follows from `L²` gradients and
   bounded coefficients on the compact `closure Ω`, so the Bochner integral is not junk.
9. `reading_main` takes `Ω` as a parameter with `SmoothBdd Ω`; `reading_abstract` is the universal form over all
   smooth bounded connected `Ω`, which is the abstract's sentence. Conclusions are read on `Ω` (the open set),
   which is the text's "throughout Ω".
10. Universe and field: everything is over `ℝ`, with `E3 = EuclideanSpace ℝ (Fin 3)`.
-/

end ReaderC
