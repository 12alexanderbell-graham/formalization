import Mathlib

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
