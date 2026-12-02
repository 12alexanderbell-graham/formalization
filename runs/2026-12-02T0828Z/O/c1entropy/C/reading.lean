import Mathlib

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
