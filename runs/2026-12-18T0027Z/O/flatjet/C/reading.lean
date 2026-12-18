import Mathlib

/-!
Blind reading C of target O (the flat-jet corollary of the smooth
no-local-isometric-immersion theorem). Written from the excerpt only.
Conventions and ambiguity choices are in the comment block after the code.
-/

namespace ReaderC

/-- The open square (-1,1)^2, with points p = (X, Y) = (p.1, p.2). -/
def square : Set (ℝ × ℝ) := Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1

/-- Smoothness order C^infinity: the natural-number cast of `⊤ : ℕ∞`, not analytic `ω`. -/
def smoothOrder : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- Coordinate vectors d/dX = (1,0) and d/dY = (0,1), indexed by Fin 2 (0 = X, 1 = Y). -/
def coordVec : Fin 2 → ℝ × ℝ := ![(1, 0), (0, 1)]

/-- `g i j` is the component g_ij of a metric on the square, indices in Fin 2 (0 = X, 1 = Y).
Smooth, symmetric, and positive definite at every point of the square. -/
def IsSmoothPosDefMetric (g : Fin 2 → Fin 2 → ℝ × ℝ → ℝ) : Prop :=
  (∀ i j, ContDiffOn ℝ smoothOrder (g i j) square) ∧
  (∀ p ∈ square, ∀ i j, g i j p = g j i p) ∧
  (∀ p ∈ square, ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < ∑ i, ∑ j, g i j p * v i * v j)

/-- The i-th partial derivative of F : (X,Y) ↦ ℝ^3 at p, a vector of ℝ^3. -/
noncomputable def partialF (F : ℝ × ℝ → Fin 3 → ℝ) (i : Fin 2) (p : ℝ × ℝ) : Fin 3 → ℝ :=
  fderiv ℝ F p (coordVec i)

/-- F is a smooth isometric immersion of U into ℝ^3 for the metric g:
F is C^infinity on U, its differential is injective at each point of U,
and the Euclidean inner products of the partials equal g_ij on U. -/
def IsSmoothIsometricImmersion (g : Fin 2 → Fin 2 → ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ))
    (F : ℝ × ℝ → Fin 3 → ℝ) : Prop :=
  ContDiffOn ℝ smoothOrder F U ∧
  (∀ p ∈ U, Function.Injective (fderiv ℝ F p)) ∧
  (∀ p ∈ U, ∀ i j, ∑ k : Fin 3, partialF F i p k * partialF F j p k = g i j p)

/-- A smooth isometric embedding: a smooth isometric immersion whose restriction to U
is a topological embedding (homeomorphism onto its image, subspace topology). -/
def IsSmoothIsometricEmbedding (g : Fin 2 → Fin 2 → ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ))
    (F : ℝ × ℝ → Fin 3 → ℝ) : Prop :=
  IsSmoothIsometricImmersion g U F ∧ Topology.IsEmbedding (fun p : U => F p.1)

/-- Every property that Theorem A states, for a metric g on the square. -/
def TheoremAProperty (g : Fin 2 → Fin 2 → ℝ × ℝ → ℝ) : Prop :=
  IsSmoothPosDefMetric g ∧
  ∀ U : Set (ℝ × ℝ), IsOpen U → (0 : ℝ × ℝ) ∈ U → U ⊆ square →
    (¬ ∃ F : ℝ × ℝ → Fin 3 → ℝ, IsSmoothIsometricImmersion g U F) ∧
    (¬ ∃ F : ℝ × ℝ → Fin 3 → ℝ, IsSmoothIsometricEmbedding g U F)

/-- The partial derivative of order α = (a, b) in the multi-index sense, ∂_X^a ∂_Y^b f,
evaluated at p. It is the (a+b)-th iterated Fréchet derivative applied to the list of
a copies of d/dX followed by b copies of d/dY. -/
noncomputable def partialOrder (f : ℝ × ℝ → ℝ) (α : ℕ × ℕ) (p : ℝ × ℝ) : ℝ :=
  iteratedFDeriv ℝ (α.1 + α.2) f p
    (fun k : Fin (α.1 + α.2) => if (k : ℕ) < α.1 then coordVec 0 else coordVec 1)

/-- Theorem A: there is a smooth positive definite metric on (-1,1)^2 with the properties above. -/
theorem reading_theoremA : ∃ g : Fin 2 → Fin 2 → ℝ × ℝ → ℝ, TheoremAProperty g :=
  sorry

/-- Corollary cor:flat-jet: the metric of Theorem A can be chosen with the Euclidean Taylor jet
at the origin: every partial derivative of every order of g_ij - δ_ij vanishes at 0. -/
theorem reading_cor_flat_jet :
    ∃ g : Fin 2 → Fin 2 → ℝ × ℝ → ℝ, TheoremAProperty g ∧
      ∀ (α : ℕ × ℕ) (i j : Fin 2),
        partialOrder (fun p => g i j p - (if i = j then (1 : ℝ) else 0)) α (0 : ℝ × ℝ) = 0 :=
  sorry

/-- Abstract's first sentence, read alone: a smooth positive definite metric on (-1,1)^2
agreeing with the Euclidean metric to every order at the origin. It is a different claim
from the corollary (it omits the non-realizability), and it is entailed by the corollary. -/
theorem reading_abstract_first_sentence :
    ∃ g : Fin 2 → Fin 2 → ℝ × ℝ → ℝ, IsSmoothPosDefMetric g ∧
      ∀ (α : ℕ × ℕ) (i j : Fin 2),
        partialOrder (fun p => g i j p - (if i = j then (1 : ℝ) else 0)) α (0 : ℝ × ℝ) = 0 :=
  sorry

end ReaderC

/-
COMMENT BLOCK: ambiguities and choices.

1. Indices. g_ij with i, j in {1,2} is written with Fin 2, where index 0 is X and index 1
   is Y. Coordinates are the fixed (X,Y) = (p.1, p.2) on the square.

2. Smoothness. "C^infinity" is ContDiffOn with order (⊤ : ℕ∞) cast to WithTop ℕ∞, so it is
   C^infinity, not analytic (the bare ⊤ of WithTop ℕ∞ would mean analytic). The metric and
   the immersion are both required to be smooth, so every fderiv / iteratedFDeriv used below
   is evaluated only where the function is differentiable (see 6 and 9).

3. Positive definiteness. Stated as strict positivity of the quadratic form for every nonzero
   real vector v at every point of the square. Symmetry g_ij = g_ji is stated separately, since
   the quadratic form alone does not force it.

4. Domain U. g is defined only on the square, so the pair (U, g) makes sense only for U
   contained in the square; we quantify over U ⊆ square. This loses nothing: for any open
   neighbourhood U' of 0, U' ∩ square is an open neighbourhood of 0 in the square, and a
   realization on U' restricts to one on it.

5. "Open neighbourhood". Read as IsOpen U together with 0 ∈ U. A non-open neighbourhood
   contains an open one, so the two readings agree.

6. Immersion and fderiv junk. Mathlib sets fderiv to 0 where a function is not
   differentiable. Our statements never rely on this: the immersion predicate starts with
   ContDiffOn on U, and U is open, so F is differentiable at every point of U. The
   injectivity clause and the partialF terms are only inside the conjunction after that
   ContDiffOn clause, and the existential ∃ F in the negated claims has the same
   conjunction, so a non-smooth F is never counted.

7. Isometry. The Euclidean inner product on ℝ^3 is written as the explicit sum
   ∑ k : Fin 3 of products of components. The condition ⟨∂_i F, ∂_j F⟩ = g_ij is imposed at
   each point of U, with the metric evaluated at that point.

8. Immersion. "Smooth isometric immersion" is read as: smooth on U, with injective differential
   at each point of U. This is the rank-2 condition from the introduction, and here
   it is also implied by the isometry plus positive definiteness; we state it anyway.

9. Partial derivatives of F and g. ∂_iF(p) = fderiv ℝ F p applied to coordVec i, i.e. the
   directional derivative along d/dX or d/dY. No other ℝ^3 structure is used.

10. Embedding. "smooth isometric embedding" = smooth isometric immersion whose restriction to U
    is an IsEmbedding (topological embedding onto its image, subspace topology). Theorem A
    states both the immersion and the embedding non-existence. The embedding clause is
    logically implied by the immersion clause, but we state it literally because
    Theorem A's "In particular" sentence states it.

11. Multi-index. α = (a, b) in ℕ × ℕ, so ∂^α = ∂_X^a ∂_Y^b. The order is a + b, and the
    derivative is iteratedFDeriv of order a + b applied to the list that puts a copies of d/dX
    first and then b copies of d/dY. For C^infinity functions the iterated derivative is
    symmetric in its slots (Schwarz), so this ordering choice does not change the value.
    The case α = (0,0) gives the value of the function at 0.

12. delta_ij. Written as (if i = j then 1 else 0 : ℝ). The function p ↦ g_ij p - delta_ij has
    the same derivatives of order at least 1 as g_ij, and at order 0 it is g_ij(0) - delta_ij.
    The jet claim is conjoined with smoothness in both theorems, so the iterated derivatives
    used there are genuine values, not Mathlib's junk 0 for non-differentiable functions.

13. Natural-number subtraction. None: the only subtraction is real (g - delta). The slot test
    uses k < a on ℕ, with no subtraction. There is no division anywhere.

14. The corollary. "The metric in Theorem A can be chosen so that ..." is read as an existence
    claim: some g satisfies TheoremAProperty g and the jet condition. It is not read as "every
    metric in Theorem A has this jet".

15. The coordinate-dependence of the jet. The jet is stated in the fixed chart (X,Y), as the
    text says. It is not a chart-free statement.

16. The second theorem, reading_abstract_first_sentence. It is included as a separate theorem.
    The first sentence alone asserts existence of a smooth positive definite metric with the
    Euclidean jet, with no non-realizability. That is a different claim from the corollary,
    which conjoins that existence with Theorem A's content. The corollary implies it.

17. Sorries. Only in the three reading theorems. The definitions are complete.
-/
