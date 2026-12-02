import Mathlib

/-! Target O, run 2026-12-02T0828Z: readers A, B, C of c1entropy, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0828Z/O/c1entropy/A/reading.lean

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

-- ===== reader B: runs/2026-12-02T0828Z/O/c1entropy/B/reading.lean

open scoped Manifold ContDiff ENNReal TensorProduct
open AlgebraicTopology CategoryTheory

noncomputable section
namespace ReaderB

/-! ## The manifold `M = S^1 × (S^2)^(q+1)` -/

/-- The 2-sphere: unit sphere of `EuclideanSpace ℝ (Fin 3)`, Mathlib's analytic manifold
modelled on `EuclideanSpace ℝ (Fin 2)` with `𝓡 2`. -/
abbrev Sph2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Stand-in for `(ℝ/100ℤ) × (S²)^(q+1)`: `Circle × (Fin (q+1) → S²)`. -/
abbrev Mq (q : ℕ) : Type := Circle × (Fin (q + 1) → Sph2)

/-- Model with corners on `Mq q`: `𝓡 1` on the circle, `ModelWithCorners.pi (𝓡 2)` on the spheres. -/
abbrev Iq (q : ℕ) :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × (Fin (q + 1) → EuclideanSpace ℝ (Fin 2)))
      (ModelProd (EuclideanSpace ℝ (Fin 1))
        (ModelPi fun _ : Fin (q + 1) => EuclideanSpace ℝ (Fin 2))) :=
  (𝓡 1).prod (ModelWithCorners.pi (fun _ : Fin (q + 1) => 𝓡 2))

/-- Mathlib has no `IsManifold` instance for `Π`-types, so the claim that `Mq q` is a smooth
manifold (and without boundary) is recorded as a (sorried) reading statement. -/
theorem readingMq_isManifold (q : ℕ) : IsManifold (Iq q) ∞ (Mq q) := sorry

theorem readingMq_boundaryless (q : ℕ) : (Iq q).Boundaryless := sorry

example (q : ℕ) : CompactSpace (Mq q) := inferInstance
example (q : ℕ) : MetricSpace (Mq q) := inferInstance
example (q : ℕ) : ChartedSpace
    (ModelProd (EuclideanSpace ℝ (Fin 1))
      (ModelPi fun _ : Fin (q + 1) => EuclideanSpace ℝ (Fin 2))) (Mq q) := inferInstance

/-! ## Topological entropy -/

section Entropy
variable {X : Type} [MetricSpace X]

/-- `S` is `(n, ε)`-separated: distinct points have `d_n(x,y) > ε`, i.e. some `j < n` with
`d(f^j x, f^j y) > ε` (for `n ≥ 1` this is `max_{j<n} d(...) > ε`). -/
def IsSeparated (f : X → X) (n : ℕ) (ε : ℝ) (S : Finset X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ j < n, ε < dist (f^[j] x) (f^[j] y)

/-- `s_f(n, ε)`: supremum of cardinalities of separated finite sets, in `ℕ∞`. -/
def sepCount (f : X → X) (n : ℕ) (ε : ℝ) : ℕ∞ :=
  ⨆ S : Finset X, ⨆ _ : IsSeparated f n ε S, (S.card : ℕ∞)

/-- `limsup_n (1/n) log s_f(n, ε)` in `EReal`. -/
def growth (f : X → X) (ε : ℝ) : EReal :=
  Filter.limsup (fun n : ℕ => ENNReal.log (sepCount f n ε : ℝ≥0∞) / (n : EReal)) Filter.atTop

/-- `h_top(f) = lim_{ε↓0} growth f ε`, as the supremum over `ε > 0`. -/
def topEntropy (f : X → X) : EReal :=
  ⨆ ε : {ε : ℝ // 0 < ε}, growth f ε.1

end Entropy

/-! ## Singular homology with real coefficients -/

/-- `H_k(X; ℝ)` as Mathlib's singular homology functor with coefficients in `ModuleCat ℝ`. -/
def Hk (k : ℕ) (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℝ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj (ModuleCat.of ℝ ℝ)).obj (TopCat.of X)

/-- Induced map `f_* : H_k(X;ℝ) → H_k(X;ℝ)`. -/
def Hmap {X : Type} [TopologicalSpace X] (k : ℕ) (f : X → X) (hf : Continuous f) :
    Hk k X →ₗ[ℝ] Hk k X :=
  (((singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj (ModuleCat.of ℝ ℝ)).map
    (TopCat.ofHom ⟨f, hf⟩)).hom

/-- `H_*(X;ℝ) = ⨁_{k=0}^{d} H_k(X;ℝ)`. -/
abbrev Htot (d : ℕ) (X : Type) [TopologicalSpace X] : Type :=
  DirectSum (Fin (d + 1)) (fun k => Hk k X)

/-- `f_*` on `H_*` (sum over `k ≤ d`). -/
def Htotmap {X : Type} [TopologicalSpace X] (d : ℕ) (f : X → X) (hf : Continuous f) :
    Htot d X →ₗ[ℝ] Htot d X :=
  DirectSum.lmap (fun k : Fin (d + 1) => Hmap k.1 f hf)

/-- Spectral radius of a real linear endomorphism: that of its complexification over `ℂ`
(Mathlib's `spectralRadius`, in `ℝ≥0∞`). -/
def specRad {V : Type*} [AddCommGroup V] [Module ℝ V] (T : V →ₗ[ℝ] V) : ℝ≥0∞ :=
  spectralRadius ℂ (LinearMap.baseChange ℂ T)

/-! ## The conjecture -/

/-- (eq:conjecture) for every `C^1` self-map of every nonempty compact smooth manifold
without boundary: `log ρ(f_*) ≤ h_top(f)`. -/
def EntropyConjecture : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type) [MetricSpace M] [CompactSpace M] [Nonempty M] [ChartedSpace H M]
    [IsManifold I ∞ M] (f : M → M) (hf : ContMDiff I I 1 f),
    ENNReal.log (specRad (Htotmap (Module.finrank ℝ E) f hf.continuous)) ≤ topEntropy f

/-- Theorem 1.1, first sentence. -/
theorem readingMain :
    ∃ q : ℕ, 0 < q ∧ ∃ (f : Mq q → Mq q) (hf : ContMDiff (Iq q) (Iq q) 1 f),
      topEntropy f = 0 ∧ Module.End.HasEigenvalue (Hmap 2 f hf.continuous) (2 : ℝ) := sorry

/-- Theorem 1.1, "In particular": `h_top = 0 < log 2 ≤ log ρ(f_*)`, with `ρ` on all of `H_*`
(sum over `k ≤ dim M = 2q+3`). -/
theorem readingMain_spectral :
    ∃ q : ℕ, 0 < q ∧ ∃ (f : Mq q → Mq q) (hf : ContMDiff (Iq q) (Iq q) 1 f),
      topEntropy f = 0 ∧ (0 : EReal) < ENNReal.log 2 ∧
      ENNReal.log 2 ≤ ENNReal.log (specRad (Htotmap (2 * q + 3) f hf.continuous)) := sorry

/-- "Thus the general C^1 self-map formulation ... has a negative answer". -/
theorem readingNegative : ¬ EntropyConjecture := sorry

end ReaderB

/-
AMBIGUITIES AND CHOICES (reader B)

1. Manifold. Mathlib has no smooth structure on ℝ/100ℤ (AddCircle 100) and no IsManifold instance
   for Pi types. I use `Circle` (analytic manifold, model `𝓡 1`) in place of ℝ/100ℤ: they are
   diffeomorphic by rescaling, and entropy/homology are diffeomorphism invariants, but the literal
   `AddCircle 100` is NOT used. The sphere factor is `Metric.sphere 0 1 ⊂ EuclideanSpace ℝ (Fin 3)`
   with `𝓡 2`. The power (S²)^(q+1) is `Fin (q+1) → Sph2`, with `piChartedSpace` and
   `ModelWithCorners.pi`. Smooth structure: Mathlib's analytic atlas (stereographic charts) and the
   product/pi atlases; `ContMDiff I I 1 f` is C^1. ContMDiff needs only ChartedSpace, which is
   inferred; the facts IsManifold ∞ and Boundaryless for `Mq q` are sorried reading theorems.
   dim M = 2q+3 (used as the upper limit of the direct sum for the Mq case); in the conjecture it is
   `finrank ℝ E`.
2. Metric: instance-based on Mq q (sup metric on Prod/Pi); entropy is defined for any metric space X
   (the definition does not assume compatibility with a charted structure; in the conjecture the
   `MetricSpace` supplies the topology, so compatibility is automatic). Independence of d is not
   claimed; the theorem 1.1 uses the product sup-metric. Nonempty is assumed in the conjecture.
3. s_f(n,ε): `⨆` in ℕ∞ over finsets (no Nat.card/ncard, no sSup in ℕ): it may be ⊤ in principle;
   no junk. "d_n > ε" is written as `∃ j<n, ε < d(f^j x, f^j y)` (equals max over j<n for n≥1, no
   max over an empty set). For nonempty X, s ≥ 1.
4. log and limsup: `ENNReal.log : ℝ≥0∞ → EReal` (log 0 = ⊥, log ⊤ = ⊤, no junk), division by `(n : EReal)`
   (n = 0 only affects finitely many terms, irrelevant to limsup), `Filter.limsup` in the complete
   lattice EReal (no unboundedness junk). h_top is thus EReal-valued and may be +∞ (and, for empty
   X, ⊥). The limit ε↓0 is replaced by the supremum over ε>0, equal to it since
   growth f ε is monotone in the right direction (smaller ε, larger s). Not proved.
5. Homology: Mathlib offers `AlgebraicTopology.singularHomologyFunctor C n`; I take C = ModuleCat ℝ,
   coefficients ModuleCat.of ℝ ℝ, X = TopCat.of M (universe 0). The induced map is that functor on
   `TopCat.ofHom ⟨f, hf⟩`, `.hom`. I defined: Hk, Hmap, Htot (direct sum over k : Fin (d+1)),
   Htotmap via DirectSum.lmap. Finite-dimensionality of H_* is not used in definitions.
6. Spectral radius: ρ(f_*) of the real map is taken as Mathlib's `spectralRadius ℂ` of the
   complexification `LinearMap.baseChange ℂ`; this includes complex eigenvalues (a real-spectrum
   version would be wrong). Value in ℝ≥0∞ (finite in finite dim). log ρ = ENNReal.log, so ρ = 0
   gives ⊥ rather than junk.
7. "Positive integer q" = `0 < q`. "Eigenvalue 2" on H_2 = `Module.End.HasEigenvalue … 2` over ℝ.
8. "In particular" separate theorem is an existence statement (repeats h_top = 0) since f is not
   named by the first theorem; "0 < log 2" is `(0:EReal) < ENNReal.log 2`.
9. Conjecture: all objects in `Type` (universe 0 because TopCat.{0}); E finite-dim real normed
   space, `I.Boundaryless`, `IsManifold I ∞ M` (smooth), M compact metric nonempty. Metric d is the
   MetricSpace instance, which is compatible with the topology by construction. The negative
   theorem is `¬ EntropyConjecture`.
-/

-- ===== reader C: runs/2026-12-02T0828Z/O/c1entropy/C/reading.lean

/-!
# Reader C, O97: a C^1 counterexample to the entropy conjecture

Only the excerpt `c1entropy/sources/excerpts.tex` was used.
The reading theorems carry `sorry`; all definitions are complete.
-/

open Manifold Filter Topology
open scoped ContDiff ENNReal

noncomputable section

namespace ReaderC

/-! ### Separated sets, d_n, and the entropy -/

section Entropy

variable {X : Type} [MetricSpace X]

/-- `d_n(x,y) = max_{0 ≤ j < n} d(f^j x, f^j y)`, the maximum over the finite set `Fin n`.
For `n = 0` this is `0` (the empty `iSup` in `ℝ`), which is harmless since only `n → ∞`
enters the entropy. -/
def dn (f : X → X) (n : ℕ) (x y : X) : ℝ :=
  ⨆ j : Fin n, dist (f^[j] x) (f^[j] y)

/-- A set is `(n, ε)`-separated when distinct points satisfy `d_n(x,y) > ε`. -/
def IsSepSet (f : X → X) (n : ℕ) (ε : ℝ) (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ε < dn f n x y

/-- `s_f(n, ε)`: the largest cardinality of an `(n, ε)`-separated set, as an element of `ℕ∞`.
We take the supremum over all separated sets, using `Set.encard` (which is `⊤` for infinite
sets), so an unbounded family gives `⊤` rather than a junk value. -/
def sepNum (f : X → X) (n : ℕ) (ε : ℝ) : ℕ∞ :=
  ⨆ (S : Set X) (_ : IsSepSet f n ε S), S.encard

/-- `log` on `ℕ∞` with values in `EReal`: `log 0 = ⊥`, `log ⊤ = ⊤`, otherwise the real log. -/
def logE (x : ℕ∞) : EReal :=
  if x = ⊤ then ⊤ else if x = 0 then ⊥ else ((Real.log (x.toNat : ℝ) : ℝ) : EReal)

/-- Topological entropy `h_top(f)` in `EReal`.
`limsup_n (1/n) log s_f(n, ε)` is taken in the complete lattice `EReal`, so it is always
defined. The limit `ε ↓ 0` is replaced by a supremum over `ε > 0`; since `s_f(n, ε)` is
non-increasing in `ε`, this equals the limit. The value may be `⊤` (infinite entropy) or `⊥`. -/
def htop (f : X → X) : EReal :=
  ⨆ (ε : ℝ) (_ : 0 < ε),
    Filter.limsup (fun n : ℕ => ((1 : EReal) / (n : EReal)) * logE (sepNum f n ε)) atTop

end Entropy

/-! ### Homology and the spectral radius -/

/-- The spectral radius of a real endomorphism `T` of a real vector space `V`, computed from
complex eigenvalues. A complex number `a + i b` is an eigenvalue of `T` when there are real
vectors `u, v`, not both zero, with `T u = a u - b v` and `T v = b u + a v`, i.e. the complex
vector `u + i v` satisfies `T (u + i v) = (a + i b)(u + i v)`. The value is the supremum of
`|a + i b|` over all such eigenvalues in `ℝ≥0∞`, so an unbounded set gives `⊤`, and the
empty set gives `0`. Mathlib has no spectral radius for real operators that sees complex
eigenvalues, so this is defined here. -/
def IsComplexEigen {V : Type} [AddCommGroup V] [Module ℝ V] (T : V →ₗ[ℝ] V) (a b : ℝ) : Prop :=
  ∃ u v : V, (u ≠ 0 ∨ v ≠ 0) ∧ T u = a • u - b • v ∧ T v = b • u + a • v

def specRad {V : Type} [AddCommGroup V] [Module ℝ V] (T : V →ₗ[ℝ] V) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (b : ℝ) (_ : IsComplexEigen T a b), ENNReal.ofReal (Real.sqrt (a ^ 2 + b ^ 2))

/-- `log` on `ℝ≥0∞` with values in `EReal`: `log 0 = ⊥`, `log ⊤ = ⊤`. -/
def logENN (x : ℝ≥0∞) : EReal :=
  if x = ⊤ then ⊤ else if x = 0 then ⊥ else ((Real.log x.toReal : ℝ) : EReal)

/-- The singular homology `H_k(X; ℝ)` as an `ℝ`-module, from Mathlib's
`singularHomologyFunctor` for `ModuleCat ℝ`. -/
abbrev Hk (k : ℕ) (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℝ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj (ModuleCat.of ℝ ℝ)).obj
    (TopCat.of X)

/-- The map `f_* : H_k(X; ℝ) → H_k(X; ℝ)` induced by a continuous map `f`. -/
def homAct (k : ℕ) {X : Type} [TopologicalSpace X] (f : X → X) (hf : Continuous f) :
    Hk k X →ₗ[ℝ] Hk k X :=
  (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj (ModuleCat.of ℝ ℝ)).map
    (TopCat.ofHom ⟨f, hf⟩)).hom

/-- Spectral radius of `f_*` on the whole of `H_*(M; ℝ) = ⊕_{k=0}^{dim M} H_k(M; ℝ)`.
Since the action is block diagonal in the degree, the eigenvalues of the sum are the union of the
eigenvalues on each `H_k`, so the spectral radius of the sum is the maximum over `k` of the
spectral radius on `H_k`. We take the supremum over `k ≤ dim M`, as in the excerpt. -/
def specRadTotal {n : ℕ} {M : Type} [TopologicalSpace M] (f : M → M) (hf : Continuous f) :
    ℝ≥0∞ :=
  ⨆ k : Fin (n + 1), specRad (homAct (k : ℕ) f hf)

/-! ### The manifold `M_q = (ℝ/100ℤ) × (S²)^{q+1}` -/

/-- The unit sphere `S² ⊆ ℝ³`, a smooth manifold through Mathlib's sphere charts. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- `M_q = (ℝ/100ℤ) × (S²)^{q+1}`, with the product topology and the sup metric.
Its dimension is `1 + 2(q+1) = 2q + 3`. -/
abbrev Mfd (q : ℕ) : Type := AddCircle (100 : ℝ) × (Fin (q + 1) → S2)

/-! ### Reading theorems

Ambiguities (see the comment block below):
* The smooth structure on `M_q` is not in Mathlib (no charted space on `AddCircle` and none on
  the finite product `Fin (q+1) → S2`). The reading theorems therefore quantify over an arbitrary
  charted space and `IsManifold` structure of model `EuclideanSpace ℝ (Fin (2q+3))`, which is
  the paper's structure only if one is picked that matches it. This is stated as an existence of
  a structure, see the notes below. -/

/-- Theorem 1.1, first sentence: there are `q ≥ 1` and a `C^1` self-map `f` of `M_q` with
`h_top(f) = 0` and `f_*` on `H_2(M_q; ℝ)` having eigenvalue `2`. -/
theorem reading_thm1_1 :
    ∃ q : ℕ, 1 ≤ q ∧
      ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin (2 * q + 3))) (Mfd q))
        (_ : IsManifold (𝓡 (2 * q + 3)) ∞ (Mfd q)),
        ∃ (f : Mfd q → Mfd q) (hf : ContMDiff (𝓡 (2 * q + 3)) (𝓡 (2 * q + 3)) 1 f),
          htop f = 0 ∧
          ∃ v : Hk 2 (Mfd q), v ≠ 0 ∧ homAct 2 f hf.continuous v = (2 : ℝ) • v := by
  sorry

/-- Theorem 1.1, "in particular": `h_top(f) = 0 < log 2 ≤ log ρ(f_*)`, where `ρ` is the spectral
radius of `f_*` on the whole of `H_*(M_q; ℝ)`. -/
theorem reading_thm1_1_in_particular :
    ∃ q : ℕ, 1 ≤ q ∧
      ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin (2 * q + 3))) (Mfd q))
        (_ : IsManifold (𝓡 (2 * q + 3)) ∞ (Mfd q)),
        ∃ (f : Mfd q → Mfd q) (hf : ContMDiff (𝓡 (2 * q + 3)) (𝓡 (2 * q + 3)) 1 f),
          htop f = 0 ∧ (0 : EReal) < Real.log 2 ∧
            ((Real.log 2 : ℝ) : EReal) ≤ logENN (specRadTotal (n := 2 * q + 3) f hf.continuous) := by
  sorry

/-- The entropy conjecture for the `C^1` self-map formulation (eq:conjecture):
`h_top(f) ≥ log ρ(f_*)` for every `C^1` self-map `f` of every compact smooth manifold `M`
without boundary (model `EuclideanSpace ℝ (Fin n)`). The compatible metric `m` is any metric
whose topology is the manifold topology; `h_top` depends only on the metric topology. -/
def EntropyConjecture : Prop :=
  ∀ (n : ℕ) (M : Type) [MetricSpace M] [CompactSpace M] [Nonempty M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (f : M → M) (hf : ContMDiff (𝓡 n) (𝓡 n) 1 f),
    htop f ≥ logENN (specRadTotal (n := n) f hf.continuous)

/-- "Thus the general C^1 self-map formulation of the entropy conjecture has a negative answer":
the negation of the conjecture. -/
theorem reading_negation : ¬ EntropyConjecture := by
  sorry

end ReaderC

/-!
## Ambiguities and choices (Reader C, O97)

1. **Circle factor and smooth structure.** `ℝ/100ℤ` is `AddCircle (100 : ℝ)`. Mathlib gives it a
   topology and a normed group, but no charted space or `IsManifold`. For `(S²)^{q+1}` Mathlib
   gives charts on `S2` (`EuclideanSpace.instChartedSpaceSphere`, `ω`-manifold) but no charted
   space on the finite product `Fin (q+1) → S2`. The reading theorems therefore state the smooth
   structure as an existentially quantified instance (`∃ (_ : ChartedSpace ...) (_ : IsManifold ...)`)
   with model `EuclideanSpace ℝ (Fin (2q+3))`. This is weaker than "the product structure"
   (it allows any structure on `M_q`), and it is the only way to state the claim without
   constructing charts. `1 ≤ q` is the positive-integer hypothesis.
2. **Metric and `h_top`.** The metric on `M_q` is the Mathlib product/sup metric (no junk).
   `h_top` uses any compatible metric, and the result is independent of the metric (as the paper
   says). The conjecture quantifies over all metric spaces `M` with a `ChartedSpace` and
   `IsManifold` structure (`EntropyConjecture`), so the metric is the topology of the manifold.
3. **`d_n`.** `d_n(x,y) = ⨆ j : Fin n, d(f^j x, f^j y)`. The `iSup` over a finite type is a
   real max; for `n = 0` it is `0`, which does not affect the limsup.
4. **Separated-set count `s_f(n,ε)`.** The count is a supremum in `ℕ∞` of `Set.encard` over
   `(n,ε)`-separated sets. Infinite sets give `⊤`; the empty set gives `0`. No `sSup` on `ℕ` of an
   empty or unbounded set is used.
5. **`log` on `ℕ∞` and entropy values.** `logE` sends `0 ↦ ⊥` and `⊤ ↦ ⊤`, otherwise
   `Real.log` of the value. `h_top` is valued in `EReal`, so it can be `⊤` (infinite entropy)
   or `⊥`. The factor `1/n` is in `EReal`; at `n = 0` it is junk, but limsup
   ignores finitely many terms.
6. **limsup and the limit ε ↓ 0.** `Filter.limsup` in `EReal` is always defined (complete
   lattice), so no junk from unbounded sequences. The limit in `ε` is written as `⨆ ε > 0`;
   since `s_f(n,ε)` is non-increasing in `ε`, the expression is monotone in `ε` and the
   supremum equals the limit.
7. **Singular homology.** Mathlib has `singularHomologyFunctor C n : C ⥤ TopCat ⥤ C`
   (`AlgebraicTopology/SingularHomology/Basic.lean`) with `C = ModuleCat ℝ`. `Hk` uses it, with
   `ModuleCat.of ℝ ℝ` as the coefficient object, which is the usual real coefficients. `homAct`
   uses `.map (TopCat.ofHom ⟨f, hf⟩)` and takes `.hom`, so `f_*` is a real linear map.
8. **Eigenvalue `2` of `f_*` on `H_2`.** Real eigenvalue: `∃ v ≠ 0, f_* v = 2 • v`.
9. **Spectral radius.** Mathlib's `spectralRadius` is over `ℂ`-Banach algebras and does not
   give the real operator's complex spectrum, so `specRad` is defined from complex eigenvalues
   `a + i b` of the real operator (see `IsComplexEigen`), with the value in `ℝ≥0∞`, giving
   `⊤` for an unbounded family and `0` for the empty family.
10. **Spectral radius on all of `H_*`.** The action is block diagonal in degree, so the spectral
    radius of the sum is the maximum over degrees. `specRadTotal` takes the supremum over
    `k ≤ dim M` (here `Fin (n+1)`, with `n = dim M`).
11. **"In particular".** Written as a separate theorem, with `log` valued in `EReal`:
    `(0 : EReal) < log 2`, and `log 2 ≤ log ρ(f_*)` by `logENN` (`log 0 = ⊥`, `log ⊤ = ⊤`).
12. **Conjecture and its negation.** `EntropyConjecture` quantifies over every compact smooth
    manifold without boundary (modelled on `EuclideanSpace ℝ (Fin n)`, `IsManifold (𝓡 n) ∞`) and
    every `C^1` self-map (`ContMDiff (𝓡 n) (𝓡 n) 1 f`). It includes `Nonempty` as in the
    excerpt. The negation is `reading_negation`.
13. **Mathlib notions used.** `ContMDiff`, `IsManifold`, `ChartedSpace`, `𝓡`, `∞`, `ModuleCat`,
    `singularHomologyFunctor`, `TopCat.ofHom`, `Set.encard`, `Filter.limsup`, `EReal`, `ℝ≥0∞`.
-/
