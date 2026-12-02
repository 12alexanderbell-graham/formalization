import Mathlib

/-!
# Reader A: blind reading of O97, "A C^1 counterexample to the entropy conjecture"

Topological entropy through separated sets, singular homology with real coefficients (Mathlib's
`AlgebraicTopology.singularHomologyFunctor`), the homological spectral radius, Theorem 1.1, its
"in particular", the conjecture (eq:conjecture) and its negation.
-/

open scoped ENNReal NNReal ContDiff Manifold Topology
open Filter Set

namespace ReaderA

/-! ## Topological entropy (separated sets) -/

section Entropy

variable {X : Type*} [MetricSpace X]

/-- `d_n(x,y) = max_{0 ≤ j < n} d(f^j x, f^j y)`.  For `n ≥ 1` the supremum is a maximum over a
finite nonempty index set; the value at `n = 0` is never used (see `growthRate`). -/
noncomputable def dn (f : X → X) (n : ℕ) (x y : X) : ℝ :=
  ⨆ j : Fin n, dist (f^[j] x) (f^[j] y)

/-- A finite set whose distinct points satisfy `d_n(x,y) > ε`. -/
def IsSeparated (f : X → X) (n : ℕ) (ε : ℝ) (S : Finset X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ε < dn f n x y

/-- `s_f(n, ε)`: the largest cardinality of an `(n, ε)`-separated set, as a supremum in `ℕ∞`
(it is `⊤` if there are separated sets of unbounded size; a supremum in `ℕ∞` is never junk). -/
noncomputable def sCount (f : X → X) (n : ℕ) (ε : ℝ) : ℕ∞ :=
  ⨆ (S : Finset X) (_ : IsSeparated f n ε S), (S.card : ℕ∞)

/-- `(1/n) log s_f(n, ε)` in `EReal`, with `ENNReal.log 0 = ⊥` and `ENNReal.log ⊤ = ⊤`. -/
noncomputable def rate (f : X → X) (n : ℕ) (ε : ℝ) : EReal :=
  (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log ((sCount f n ε : ℕ∞) : ℝ≥0∞)

/-- `limsup_{n → ∞} (1/n) log s_f(n, ε)`, taken over `n ≥ 1` (the sequence is reindexed by
`n ↦ n + 1`), in the complete lattice `EReal`, so it is never a junk value. -/
noncomputable def growthRate (f : X → X) (ε : ℝ) : EReal :=
  limsup (fun n : ℕ => rate f (n + 1) ε) atTop

/-- `h_top(f) = L` means `lim_{ε ↓ 0} limsup_n (1/n) log s_f(n, ε) = L` in `EReal`
(so `h_top` may be `+∞`; the limit is stated as a genuine `Tendsto`, not via `lim`). -/
def HasTopEntropy (f : X → X) (L : EReal) : Prop :=
  Tendsto (growthRate f) (𝓝[>] (0 : ℝ)) (𝓝 L)

end Entropy

/-- A metric structure on `X` is compatible if it induces the given topology. -/
def IsCompatibleMetric {X : Type*} [t : TopologicalSpace X] (m : MetricSpace X) : Prop :=
  m.toUniformSpace.toTopologicalSpace = t

/-! ## Singular homology with real coefficients and the spectral radius -/

open CategoryTheory AlgebraicTopology

/-- `H_k(X; ℝ)`: Mathlib's singular homology functor with coefficients the `ℝ`-module `ℝ`. -/
noncomputable def Hk (k : ℕ) (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℝ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj (ModuleCat.of ℝ ℝ)).obj (TopCat.of X)

/-- The induced map `f_* : H_k(X; ℝ) → H_k(X; ℝ)`. -/
noncomputable def fStar (k : ℕ) {X : Type} [TopologicalSpace X] (f : C(X, X)) :
    Hk k X →ₗ[ℝ] Hk k X :=
  (((singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj (ModuleCat.of ℝ ℝ)).map
    (TopCat.ofHom f)).hom

/-- `H_*(X; ℝ) = ⊕_{k=0}^{m} H_k(X; ℝ)` (a finite direct sum, written as a finite product). -/
abbrev HTot (m : ℕ) (X : Type) [TopologicalSpace X] : Type :=
  ∀ k : Fin (m + 1), Hk k X

/-- `f_*` acting on `H_*(X; ℝ)` degreewise. -/
noncomputable def fStarTot (m : ℕ) {X : Type} [TopologicalSpace X] (f : C(X, X)) :
    HTot m X →ₗ[ℝ] HTot m X :=
  LinearMap.pi fun k => (fStar k f).comp (LinearMap.proj k)

/-- Spectral radius of a real linear endomorphism: the supremum of `|μ|` over the complex
eigenvalues `μ` (eigenvalues of the complexification `ℂ ⊗ V`), in `ℝ≥0∞`.  On a
finite-dimensional space this is the maximal modulus of the roots of the characteristic polynomial;
it is `0` on the zero space. -/
noncomputable def specRad {V : Type*} [AddCommGroup V] [Module ℝ V] (T : V →ₗ[ℝ] V) : ℝ≥0∞ :=
  ⨆ (μ : ℂ) (_ : Module.End.HasEigenvalue (T.baseChange ℂ) μ), ((‖μ‖₊ : ℝ≥0) : ℝ≥0∞)

/-! ## The manifold `M = (ℝ/100ℤ) × (S²)^{q+1}` -/

instance : Fact (0 < (100 : ℝ)) := ⟨by norm_num⟩

/-- `ℝ/100ℤ` is given the smooth structure transported from the unit circle `Circle ⊆ ℂ`
along the homeomorphism `t ↦ exp(2π i t / 100)` (Mathlib's `AddCircle.homeomorphCircle`). -/
@[instance_reducible]
noncomputable def circleCharts : ChartedSpace Circle (AddCircle (100 : ℝ)) :=
  (AddCircle.homeomorphCircle (by norm_num : (100 : ℝ) ≠ 0)).toOpenPartialHomeomorph
    |>.singletonChartedSpace (by simp)

noncomputable instance : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (AddCircle (100 : ℝ)) :=
  @ChartedSpace.comp (EuclideanSpace ℝ (Fin 1)) _ Circle _ (AddCircle (100 : ℝ)) _ _ circleCharts

/-- The round sphere `S² ⊆ ℝ³` with Mathlib's stereographic smooth structure, modelled on `ℝ²`. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- `M_q = (ℝ/100ℤ) × (S²)^{q+1}`. -/
abbrev M (q : ℕ) : Type := AddCircle (100 : ℝ) × (Fin (q + 1) → S2)

/-- Model vector space `ℝ¹ × (ℝ²)^{q+1}` of `M_q`. -/
abbrev EM (q : ℕ) : Type := EuclideanSpace ℝ (Fin 1) × (Fin (q + 1) → EuclideanSpace ℝ (Fin 2))

/-- Model space of `M_q` (the same space, with Mathlib's product type tags). -/
abbrev HM (q : ℕ) : Type :=
  ModelProd (EuclideanSpace ℝ (Fin 1)) (ModelPi fun _ : Fin (q + 1) => EuclideanSpace ℝ (Fin 2))

/-- The (boundaryless) model with corners of `M_q`. -/
noncomputable def IM (q : ℕ) : ModelWithCorners ℝ (EM q) (HM q) :=
  (𝓡 1).prod (ModelWithCorners.pi fun _ : Fin (q + 1) => 𝓡 2)

noncomputable example (q : ℕ) : ChartedSpace (HM q) (M q) := inferInstance
example (q : ℕ) : CompactSpace (M q) := inferInstance
example (q : ℕ) : Module.finrank ℝ (EM q) = 2 * q + 3 := by
  simp [Module.finrank_prod, Module.finrank_pi_fintype]; ring

/-! ## Theorem 1.1 -/

/-- Theorem 1.1 (both sentences): there are `q ≥ 1` and a `C^1` self-map `f` of the compact smooth
manifold `M_q` with `h_top(f) = 0` (for every compatible metric) and such that
`f_* : H_2(M; ℝ) → H_2(M; ℝ)` has eigenvalue `2`.  That the charted space `M_q` is a smooth
manifold is included as a conjunct (Mathlib has no `IsManifold` instance for finite products
`ModelPi`, nor a smooth structure on `AddCircle`). -/
theorem reading_thm_1_1 :
    ∃ q : ℕ, 0 < q ∧ IsManifold (IM q) ∞ (M q) ∧
      ∃ f : C(M q, M q), ContMDiff (IM q) (IM q) 1 f ∧
        (∀ m : MetricSpace (M q), IsCompatibleMetric m → @HasTopEntropy (M q) m f 0) ∧
        Module.End.HasEigenvalue (fStar 2 f) 2 := sorry

/-- Theorem 1.1, "In particular": `h_top(f) = 0 < log 2 ≤ log ρ(f_*)`, where `ρ(f_*)` is the
spectral radius of `f_*` on `H_*(M; ℝ) = ⊕_{k=0}^{dim M} H_k(M; ℝ)`, `dim M = 2q + 3`. -/
theorem reading_thm_1_1_in_particular :
    ∃ q : ℕ, 0 < q ∧ IsManifold (IM q) ∞ (M q) ∧
      ∃ f : C(M q, M q), ContMDiff (IM q) (IM q) 1 f ∧
        (∀ m : MetricSpace (M q), IsCompatibleMetric m → @HasTopEntropy (M q) m f 0) ∧
        (0 : EReal) < ((Real.log 2 : ℝ) : EReal) ∧
        ((Real.log 2 : ℝ) : EReal) ≤
          ENNReal.log (specRad (fStarTot (Module.finrank ℝ (EM q)) f)) := sorry

/-! ## The conjecture (eq:conjecture) and its negative answer -/

/-- The general `C^1` self-map formulation of the entropy conjecture: for every `C^1` map `f` of a
(nonempty, Hausdorff) compact smooth manifold without boundary, `h_top(f) ≥ log ρ(f_*)`.
The manifold is modelled on a finite-dimensional real normed space `E` via a model with corners
`I`, smooth means `C^∞`, "without boundary" is `BoundarylessManifold I M`, and `dim M = finrank E`.
`h_top` is computed in any compatible metric. -/
def EntropyConjecture : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
    [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    (f : C(M, M)), ContMDiff I I 1 f →
      ∀ m : MetricSpace M, IsCompatibleMetric m →
        ∀ L : EReal, @HasTopEntropy M m f L →
          ENNReal.log (specRad (fStarTot (Module.finrank ℝ E) f)) ≤ L

/-- "Thus the general `C^1` self-map formulation of the entropy conjecture has a negative
answer." -/
theorem reading_negative_answer : ¬ EntropyConjecture := sorry

end ReaderA

/-
Ambiguities and choices.

1. Manifold M. `ℝ/100ℤ` is Mathlib's `AddCircle 100` (quotient topology); Mathlib has no smooth
   structure on it, so I transport the one of the unit circle `Circle ⊆ ℂ` (Mathlib's
   stereographic structure, model `EuclideanSpace ℝ (Fin 1)`) along `AddCircle.homeomorphCircle`,
   t ↦ exp(2π i t/100); this is the standard smooth structure. `S²` is the unit sphere in
   `EuclideanSpace ℝ (Fin 3)` with Mathlib's stereographic charts (model `EuclideanSpace ℝ (Fin 2)`).
   `(S²)^{q+1}` is the function type `Fin (q+1) → S²` with Mathlib's `piChartedSpace`, and `M` is
   the binary product. Model space: `ℝ¹ × (ℝ²)^{q+1}` (type-tagged `ModelProd`/`ModelPi`), model
   with corners `(𝓡 1).prod (ModelWithCorners.pi fun _ => 𝓡 2)`, which has empty boundary.
   Mathlib provides no `IsManifold` instance for `ModelPi` products nor for my transported
   structure on `AddCircle`, so "M is a smooth (C^∞) manifold" is stated as a conjunct of the
   reading theorems rather than proved. `C^1` = `ContMDiff (IM q) (IM q) 1`. Compactness is a
   Mathlib instance (checked by `example`). `dim M = finrank (EM q) = 2q+3` (checked by `example`).

2. Metric and entropy. "For a compatible metric d": I quantify over every `MetricSpace` structure
   inducing the manifold topology (the paper says h_top is independent of d; I do not use that
   fact, but claim `h_top(f) = 0` for every compatible metric, and the conjecture for every
   compatible metric, so its negation says some compatible metric gives a smaller value).
   `d_n` is a `⨆` over `Fin n`, which for `n ≥ 1` is the finite maximum; `n = 0` is never used
   because the limsup is taken over the sequence `n ↦ rate (n+1)`, i.e. over `n ≥ 1`.
   `s_f(n, ε)` is the supremum in `ℕ∞` of cardinalities of finite separated sets (so an infinite
   separated set gives `⊤`, and "largest" is the supremum; on a compact space it is finite and
   attained). `log` is `ENNReal.log : ℝ≥0∞ → EReal` (log 0 = ⊥, log ⊤ = ⊤, no junk; for nonempty M
   one has `s ≥ 1`). `(1/n)` multiplies in `EReal`. The `limsup` is in the complete lattice `EReal`
   (an unbounded sequence gives ⊤, not junk). The limit as ε ↓ 0 is a genuine `Tendsto` along
   `𝓝[>] 0` into `EReal`, stated as the predicate `HasTopEntropy f L`; h_top may be `+∞`.
   "h_top(f) = 0" is `HasTopEntropy f 0`. In the conjecture, "h_top(f) ≥ log ρ" is
   "every limit value L satisfies log ρ ≤ L" (the limit exists, the inner quantity being monotone
   in ε, so this is the intended statement; its negation then asserts the limit exists and is
   strictly below log ρ).

3. Homology. Mathlib offers `AlgebraicTopology.singularHomologyFunctor C n : C ⥤ TopCat ⥤ C`; I use
   `C = ModuleCat ℝ` and coefficient object `ModuleCat.of ℝ ℝ`, and the induced map of
   `TopCat.ofHom f`. Only the bundling `H_*(M; ℝ) = ⊕_{k=0}^{dim M} H_k` (finite product over
   `Fin (dim M + 1)`), the degreewise map on it, and the spectral radius are defined by me.
   The spectral radius ρ is the supremum of |μ| over complex eigenvalues μ of the
   complexification `(f_*).baseChange ℂ` (a real map's spectral radius uses complex eigenvalues;
   Mathlib's `spectralRadius ℝ` would only see real spectrum). It lives in `ℝ≥0∞` (supremum, no
   junk; it equals the usual ρ because H_*(M; ℝ) is finite-dimensional for a compact manifold), and
   `log ρ` is `ENNReal.log`, so ρ = 0 would give `log ρ = ⊥` rather than Real.log's junk 0.
   "f_* : H_2 → H_2 has eigenvalue 2" is `Module.End.HasEigenvalue (fStar 2 f) 2` over ℝ.

4. Theorem 1.1: "a positive integer q" is `0 < q`. Both sentences of the first statement are one
   theorem; the "In particular" is a separate theorem restating the existence of such q, f with
   `h_top(f) = 0`, `0 < log 2` and `log 2 ≤ log ρ(f_*)` on the whole of H_*. I state the
   "in particular" existentially (same kind of object), not as an implication from the first.

5. Conjecture: quantified over all compact, Hausdorff, nonempty smooth (C^∞) manifolds modelled on a
   finite-dimensional real normed space with `BoundarylessManifold`, all types in `Type`. The
   excerpt's standing assumption "nonempty" is kept. Second countability is not assumed (it follows
   for compact Hausdorff manifolds). The `C^1` self-map is bundled as `C(M, M)` (continuity
   follows from C^1 anyway) with the hypothesis `ContMDiff I I 1 f`.
   "Thus the general C^1 self-map formulation ... has a negative answer" is `¬ EntropyConjecture`.
-/
