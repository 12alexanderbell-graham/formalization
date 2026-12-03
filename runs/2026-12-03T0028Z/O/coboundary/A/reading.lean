import Mathlib

/-!
# Reader A: bounded-degree coboundary expanders in every dimension (O124)

Blind reading of the abstract, the definitions of the introduction and Theorem 1.1 of
"Bounded-degree coboundary expanders in every dimension".

Simplicial complexes are abstract: a finite down-closed family of nonempty finite sets of
vertices. Cochains have coefficients in `ZMod 2`.
-/

namespace ReaderA

open Filter

/-! ## Finite abstract simplicial complexes -/

/-- A finite abstract simplicial complex on the vertex type `V`: a finite family of nonempty
finsets, closed under taking nonempty subsets. -/
structure SComplex (V : Type*) [DecidableEq V] where
  faces : Finset (Finset V)
  nonempty_of_mem : ∀ σ ∈ faces, σ.Nonempty
  down_closed : ∀ σ ∈ faces, ∀ τ : Finset V, τ ⊆ σ → τ.Nonempty → τ ∈ faces

namespace SComplex

variable {V : Type*} [DecidableEq V] (Y : SComplex V)

/-- `Y(i)`: the faces with `i + 1` vertices. -/
def face (i : ℕ) : Finset (Finset V) := Y.faces.filter fun σ => σ.card = i + 1

/-- `Y` is pure `s`-dimensional: it has an `s`-face, every face has at most `s + 1` vertices,
and every face is contained in an `s`-face. -/
def IsPure (s : ℕ) : Prop :=
  (Y.face s).Nonempty ∧ (∀ σ ∈ Y.faces, σ.card ≤ s + 1) ∧
    ∀ σ ∈ Y.faces, ∃ τ ∈ Y.face s, σ ⊆ τ

/-- `Y` is connected: it has a vertex, and any two vertices are joined by a path of edges
(the relation `{a, b} ∈ Y`). -/
def IsConnected : Prop :=
  (Y.face 0).Nonempty ∧
    ∀ u v : V, {u} ∈ Y.faces → {v} ∈ Y.faces →
      Relation.ReflTransGen (fun a b : V => ({a, b} : Finset V) ∈ Y.faces) u v

/-- Every vertex belongs to at most `D` faces of dimension `d`. -/
def DegreeLE (d D : ℕ) : Prop :=
  ∀ v : V, ((Y.face d).filter fun τ => v ∈ τ).card ≤ D

/-- `C^i(Y; 𝔽₂)`: functions from `Y(i)` to `𝔽₂`. -/
abbrev Cochain (i : ℕ) : Type _ := ↥(Y.face i) → ZMod 2

/-- The weight `w_i^Y(σ) = #{τ ∈ Y(s) : σ ⊆ τ} / (binom(s+1, i+1) · |Y(s)|)` for a pure
`s`-dimensional `Y`. The denominator is positive when `i ≤ s` and `Y(s)` is nonempty. -/
noncomputable def weight (s i : ℕ) (σ : Finset V) : ℝ :=
  (((Y.face s).filter fun τ => σ ⊆ τ).card : ℝ) /
    (((s + 1).choose (i + 1) : ℝ) * ((Y.face s).card : ℝ))

/-- `‖f‖_{Y,i} = ∑_{σ : f σ ≠ 0} w_i^Y(σ)` (for `Y` pure of dimension `s`). -/
noncomputable def cnorm (s i : ℕ) (f : Y.Cochain i) : ℝ :=
  ∑ σ ∈ (Finset.univ.filter fun σ : ↥(Y.face i) => f σ ≠ 0), Y.weight s i σ.1

/-- The coboundary `δ_i : C^i → C^{i+1}`,
`(δ_i f)(τ) = ∑_{σ ⊂ τ, |σ| = i + 1} f(σ)` in `𝔽₂`. Every such `σ` is a face of `Y` (down
closure), so the sum runs over the `i`-faces contained in `τ`. -/
def cobdry (i : ℕ) : Y.Cochain i →ₗ[ZMod 2] Y.Cochain (i + 1) :=
  LinearMap.pi fun τ : ↥(Y.face (i + 1)) =>
    ∑ σ ∈ (Finset.univ.filter fun σ : ↥(Y.face i) => σ.1 ⊆ τ.1),
      (LinearMap.proj σ : Y.Cochain i →ₗ[ZMod 2] ZMod 2)

/-- The constant functions in `C^i`. -/
def constants (i : ℕ) : Submodule (ZMod 2) (Y.Cochain i) :=
  LinearMap.range (LinearMap.pi fun _ : ↥(Y.face i) => (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2))

/-- `B^i(Y) = im δ_{i-1}`, with `B^0(Y)` the constant functions. -/
def coboundaries : (i : ℕ) → Submodule (ZMod 2) (Y.Cochain i)
  | 0 => Y.constants 0
  | i + 1 => LinearMap.range (Y.cobdry i)

/-- `Z^i(Y) = ker δ_i` (recorded for reference). -/
def cocycles (i : ℕ) : Submodule (ZMod 2) (Y.Cochain i) := LinearMap.ker (Y.cobdry i)

open Classical in
/-- `dist_{Y,i}(f, A) = min_{a ∈ A} ‖f - a‖_{Y,i}`, a minimum over the finite nonempty set of
elements of the subspace `A` (which contains `0`). -/
noncomputable def cdist (s i : ℕ) (f : Y.Cochain i) (A : Submodule (ZMod 2) (Y.Cochain i)) : ℝ :=
  (Finset.univ.filter fun a : Y.Cochain i => a ∈ A).inf'
    ⟨0, by simp⟩ fun a => Y.cnorm s i (f - a)

end SComplex

/-! ## Theorem 1.1 -/

/-- The conclusion of Theorem 1.1 in dimension `d`: there are `D < ∞`, `ε > 0` and finite
connected pure `d`-dimensional complexes `X_m` with `|X_m(0)| → ∞`, each vertex in at most `D`
faces of dimension `d`, and `‖δ_i f‖_{X_m,i+1} ≥ ε · dist_{X_m,i}(f, B^i(X_m))` for all `m`,
all `0 ≤ i < d` and all `f ∈ C^i(X_m; 𝔽₂)`. Vertices are natural numbers (every finite complex
is isomorphic to one on `ℕ`). -/
def BoundedDegreeCoboundaryExpanders (d : ℕ) : Prop :=
  ∃ D : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ X : ℕ → SComplex ℕ,
    (∀ m, (X m).IsConnected) ∧ (∀ m, (X m).IsPure d) ∧
    Tendsto (fun m => ((X m).face 0).card) atTop atTop ∧
    (∀ m, (X m).DegreeLE d D) ∧
    ∀ m, ∀ i : ℕ, i < d → ∀ f : (X m).Cochain i,
      ε * (X m).cdist d i f ((X m).coboundaries i) ≤ (X m).cnorm d (i + 1) ((X m).cobdry i f)

/-- Theorem 1.1: for every integer `d ≥ 3` the conclusion holds (the constants `D`, `ε`
depend only on `d`; they are chosen before the sequence and do not depend on `m`, `i`, `f`). -/
theorem reading_thm_1_1 : ∀ d : ℕ, 3 ≤ d → BoundedDegreeCoboundaryExpanders d := sorry

/-! ## The abstract's last sentence -/

/-- Abstract, last sentence: bounded-degree `𝔽₂` coboundary expanders exist in every positive
dimension, read as the conclusion of Theorem 1.1 for every `d ≥ 1`. -/
theorem reading_abstract_every_dimension :
    ∀ d : ℕ, 1 ≤ d → BoundedDegreeCoboundaryExpanders d := sorry

end ReaderA

/-
Ambiguities and choices (Reader A).

1. Simplicial complexes. Abstract complexes (`SComplex V`): a `Finset` of nonempty `Finset V`,
   closed under nonempty subsets. Mathlib's `Geometry.SimplicialComplex` is geometric
   (simplices embedded in a vector space, affinely independent vertices), which is extra
   structure the paper does not use; the paper's notions (faces, inclusion, counts) are purely
   combinatorial, so the abstract notion is the faithful one. Finiteness is built in (the face
   family is a `Finset`). In Theorem 1.1 the vertex type is `ℕ` for all `m`; every finite
   complex is isomorphic to one with vertices in `ℕ`, and all notions are invariant under
   isomorphism, so nothing is lost. Elements of `V` that are not vertices of `Y` play no role.

2. `Y(i)` = faces with `i + 1` vertices (`face i`). Dimension = (number of vertices) - 1, handled
   without ℕ subtraction by indexing with `i + 1`.

3. Pure `s`-dimensional: there is an `s`-face, no face has more than `s + 1` vertices, every
   face lies in an `s`-face. The paper's "purity" sentence names only the last condition; the
   first two express "`s`-dimensional" (and the first makes `|Y(s)| ≠ 0`).

4. Weights and norm: the dimension `s` enters the weights, so `weight`, `cnorm`, `cdist` take
   `s` explicitly; in the theorem `s = d`. Division by zero: the denominator
   `binom(s+1, i+1) · |Y(s)|` is positive whenever `i ≤ s` and `Y(s)` is nonempty; in the theorem
   it is used with `i ≤ d` (norm of `f ∈ C^i`, `i < d`) and `i + 1 ≤ d` (norm of `δ_i f`) on
   pure `d`-dimensional complexes, so `x / 0` never occurs. The norm sums the weight over the
   support of `f`, literally.

5. Coboundary. The paper sums over subsets `σ ⊂ τ` with `|σ| = i + 1`; by down-closure these are
   exactly the elements of `Y(i)` contained in `τ`, which is how `cobdry` is written. It is
   built as a `ZMod 2`-linear map so that `B^i` is a subspace.

6. `B^i`: for `i = 0` the constants, for `i + 1` the range of `δ_i`; pattern matching avoids
   `i - 1` in ℕ. `Z^i` is recorded but not used in any claim.

7. `dist_{Y,i}(f, A)`: a minimum (`Finset.inf'`) over the elements of the subspace `A`, a finite
   nonempty set (`0 ∈ A`), so no `sInf` of an empty set. The cochain space is finite since
   `Y(i)` is.

8. Connectedness: of the 1-skeleton, via the reflexive-transitive closure of the relation
   "`{a, b}` is a face", for any two vertices (singleton faces), plus nonemptiness. With
   `a = b`, `{a, a} = {a}`; this is harmless (reflexivity is already present). Intermediate
   points of a path are automatically vertices by down-closure.

9. Bounded degree: `D` is a natural number (a finite bound on a count); "every vertex belongs to
   at most `D` faces of dimension `d`" is `DegreeLE d D`, quantified over all elements of the
   vertex type (non-vertices belong to no face).

10. `|X_m(0)| → ∞`: `Tendsto (fun m => (X m).face 0 |>.card) atTop atTop`, the cardinality of a
    finset (no infinite-cardinality junk).

11. Quantifier order: `∀ d ≥ 3, ∃ D ε X, ∀ m, ∀ i < d, ∀ f, …`. So `D`, `ε` are independent of
    `m`, `i`, `f` (they may depend on `d`, as the paper allows).

12. The abstract's last sentence. "Bounded-degree `𝔽₂` coboundary expanders in every positive
    dimension" is read as `BoundedDegreeCoboundaryExpanders d` for all `d ≥ 1`: an infinite
    family of finite connected pure `d`-dimensional complexes, sizes tending to infinity, with a
    uniform bound on the number of top faces at each vertex and uniform expansion against
    coboundaries (`B^i`) in every degree `0 ≤ i < d`. For `d = 1` this is a family of bounded
    degree expander graphs (`i = 0`, `B^0` = constants: the edge boundary of a vertex set
    controls its normalized distance from `∅` or the whole vertex set). For `d = 2` it is the
    two-dimensional coboundary expansion in degrees `0` and `1`, including vanishing of
    `H^1(X; 𝔽₂)`. The source attributes the cases `d = 1, 2` to earlier work; this file states
    the combined claim. The bounded-degree condition is on top faces at each vertex, as in
    Theorem 1.1; for a pure complex of fixed dimension this is equivalent to bounding all faces
    at each vertex.

Junk-value audit: no ℕ subtraction; the only division is in `weight`, discussed in item 4; no
`sSup`/`sInf`; no infinite cardinalities; no logarithms, powers, derivatives or integrals.
-/
