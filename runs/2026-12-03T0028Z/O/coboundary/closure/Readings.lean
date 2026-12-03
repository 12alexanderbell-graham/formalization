import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)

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
end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)

namespace ReaderB

open Filter Topology
open scoped Classical

/-! Bounded-degree coboundary expanders: reading of the statements. -/

/-- A finite abstract simplicial complex on the vertex type `V`: a finite family of nonempty
finsets (the faces), closed under taking nonempty subsets. -/
structure SC (V : Type) where
  faces : Finset (Finset V)
  nonempty_of_mem : ∀ σ ∈ faces, σ.Nonempty
  down_closed : ∀ σ ∈ faces, ∀ τ : Finset V, τ ⊆ σ → τ.Nonempty → τ ∈ faces

namespace SC

variable {V : Type} (Y : SC V)

/-- `Y(i)`: faces with `i + 1` vertices. -/
def level (i : ℕ) : Finset (Finset V) := Y.faces.filter fun σ => σ.card = i + 1

/-- Pure of dimension `s`: there is a face with `s + 1` vertices, no face has more, and every
face lies in a face with `s + 1` vertices. -/
def IsPure (s : ℕ) : Prop :=
  (Y.level s).Nonempty ∧ (∀ σ ∈ Y.faces, σ.card ≤ s + 1) ∧
    ∀ σ ∈ Y.faces, ∃ τ ∈ Y.level s, σ ⊆ τ

/-- The `i`-faces, as a type. -/
abbrev Face (i : ℕ) : Type := {σ : Finset V // σ ∈ Y.level i}

/-- Cochains `C^i(Y; 𝔽₂)`: functions `Y(i) → ZMod 2`. -/
abbrev Cochain (i : ℕ) : Type := Y.Face i → ZMod 2

/-- The weight `w_i^Y(σ) = #{τ ∈ Y(s) : σ ⊆ τ} / (C(s+1, i+1) |Y(s)|)`, as a real number. -/
noncomputable def weight (s i : ℕ) (σ : Y.Face i) : ℝ :=
  ((((Y.level s).filter fun τ => σ.1 ⊆ τ).card : ℕ) : ℝ) /
    (((Nat.choose (s + 1) (i + 1) : ℕ) : ℝ) * (((Y.level s).card : ℕ) : ℝ))

/-- `‖f‖_{Y,i} = ∑_{σ : f σ ≠ 0} w_i^Y(σ)` (for `Y` pure of dimension `s`). -/
noncomputable def cnorm (s i : ℕ) (f : Y.Cochain i) : ℝ :=
  ∑ σ ∈ Finset.univ.filter fun σ : Y.Face i => f σ ≠ 0, Y.weight s i σ

/-- The coboundary `δ_i : C^i → C^{i+1}`, `(δ_i f)(τ) = ∑_{σ ⊂ τ, |σ| = i+1} f(σ)` in `𝔽₂`,
as the matrix–vector product with the incidence matrix (`σ ⊆ τ`). Linear by construction. -/
noncomputable def cobound (i : ℕ) : Y.Cochain i →ₗ[ZMod 2] Y.Cochain (i + 1) :=
  Matrix.mulVecLin
    (Matrix.of fun (τ : Y.Face (i + 1)) (σ : Y.Face i) => if σ.1 ⊆ τ.1 then (1 : ZMod 2) else 0)

/-- `B^i`: for `i = 0` the constant functions, for `i + 1` the image of `δ_i`. -/
noncomputable def coboundaries : (i : ℕ) → Submodule (ZMod 2) (Y.Cochain i)
  | 0 => Submodule.span (ZMod 2) {fun _ => (1 : ZMod 2)}
  | i + 1 => LinearMap.range (Y.cobound i)

/-- `dist_{Y,i}(f, A) = min_{a ∈ A} ‖f - a‖_{Y,i}`, a minimum over the finite set `A`
(nonempty since it contains `0`; `Finset.inf'`, not `sInf`). -/
noncomputable def cdist (s i : ℕ) (f : Y.Cochain i) (A : Submodule (ZMod 2) (Y.Cochain i)) : ℝ :=
  (Finset.univ.filter fun a : Y.Cochain i => a ∈ A).inf'
    ⟨0, by simp⟩ (fun a => Y.cnorm s i (f - a))

/-- The graph on the vertices: `u ~ v` when `{u, v}` is a face and `u ≠ v`. -/
def skeleton : SimpleGraph V := SimpleGraph.fromRel fun u v => ({u, v} : Finset V) ∈ Y.faces

/-- Connected: any two vertices of the complex (`{v}` a face) are joined by a path of edges. -/
def IsConnected : Prop :=
  ∀ u v : V, ({u} : Finset V) ∈ Y.faces → ({v} : Finset V) ∈ Y.faces → Y.skeleton.Reachable u v

/-- Every vertex lies in at most `D` faces of dimension `d` (those with `d + 1` vertices). -/
def DegreeBound (d D : ℕ) : Prop :=
  ∀ v : V, ((Y.level d).filter fun σ => v ∈ σ).card ≤ D

end SC

/-- The statement of Theorem 1.1 for one dimension `d`: there are `D`, `ε > 0` and finite
connected pure `d`-dimensional complexes `X_m` (on vertex types `Fin (n m)`) with
`|X_m(0)| → ∞`, every vertex in at most `D` faces of dimension `d`, and
`‖δ_i f‖_{X_m,i+1} ≥ ε dist_{X_m,i}(f, B^i)` for all `m`, `0 ≤ i < d` and cochains `f`. -/
def BoundedDegreeCoboundaryExpanders (d : ℕ) : Prop :=
  ∃ (D : ℕ) (ε : ℝ), 0 < ε ∧ ∃ (n : ℕ → ℕ) (X : ∀ m, SC (Fin (n m))),
    (∀ m, (X m).IsPure d) ∧ (∀ m, (X m).IsConnected) ∧
    Tendsto (fun m => ((X m).level 0).card) atTop atTop ∧
    (∀ m, (X m).DegreeBound d D) ∧
    ∀ m (i : ℕ), i < d → ∀ f : (X m).Cochain i,
      ε * (X m).cdist d i f ((X m).coboundaries i) ≤ (X m).cnorm d (i + 1) ((X m).cobound i f)

/-- Theorem 1.1: for every `d ≥ 3` the above holds (constants chosen after `d`, before `m`,
`i`, `f`). -/
theorem reading_thm11 : ∀ d : ℕ, 3 ≤ d → BoundedDegreeCoboundaryExpanders d := by
  sorry

/-- The abstract's last sentence: bounded-degree `𝔽₂` coboundary expanders exist in every
positive dimension, where "coboundary expander of dimension `s`" is read uniformly as
`BoundedDegreeCoboundaryExpanders s` (uniform `𝔽₂` coboundary expansion in all degrees `< s`,
connected pure `s`-dimensional complexes, bounded `s`-face degree, growing size). -/
theorem reading_abstract : ∀ s : ℕ, 1 ≤ s → BoundedDegreeCoboundaryExpanders s := by
  sorry

/-!
Ambiguities and choices.

* Complex: abstract (a finite set of nonempty finsets of a vertex type, down-closed under
  nonempty subsets), not Mathlib's geometric `Geometry.SimplicialComplex`, because the paper
  uses purely combinatorial faces `Y(i)`, weights and counts. The sequence uses vertex types
  `Fin (n m)` (an arbitrary finite vertex type up to relabeling). A vertex of the type that is
  not a face `{v}` is not counted: `|X(0)|` is `(level 0).card`.
* Purity: nonempty top level, no face bigger than `s + 1` vertices, and every face is
  contained in a top face. Nonemptiness of `Y(s)` avoids a zero denominator in the weights;
  `i ≤ s` makes `choose (s+1) (i+1) ≠ 0`. All weights are real divisions with positive
  denominators in the cases used (`i + 1 ≤ d`).
* Cochains live on a subtype of faces, so there is no value on non-faces. The coboundary
  sums over all `i`-faces `σ ⊆ τ`, which equals the sum over the `(i+1)`-element subsets of `τ`
  because the complex is down-closed.
* `B^0` is the span of the constant function `1` (the constants `0, 1` in `𝔽₂`).
  `B^{i+1}` is `range δ_i`. For `i ≥ 1` this is as in the paper.
* `dist` is a `Finset.inf'` over the finite subspace (nonempty: contains `0`), exact minimum;
  no `sInf`. Cardinalities are of finite sets only.
* The inequality is stated for `0 ≤ i < d` with the weights at level `i+1 ≤ d`, so `i` is a
  natural number with no subtraction.
* Constants: `D : ℕ` (so `D < ∞`) and `ε : ℝ` positive are chosen after `d` and before the
  sequence index `m`, `i` and `f`.
* "Connected": the graph on `{v}`-vertices whose edges are the 1-faces is connected
  (reachability of every pair). The paper does not define it; this is the standard meaning.
* "Coboundary expander in dimensions 1 and 2": read the same way (graphs: `δ_0`
  expansion relative to constants, i.e. `‖δ_0 f‖ ≥ ε dist(f, constants)`; dimension 2: `i = 0, 1`).
  The theorem for `s = 1, 2` is the "known" graph and 2-dimensional results quoted by the
  paper, whose exact normalizations may differ from the weights used here. The paper's last
  sentence is stated here uniformly with this one definition for all `s ≥ 1`; this is an
  interpretation, not a quotation.
-/

end ReaderB
end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)

/-!
Blind reading of the bounded-degree coboundary expander paper (O124), written from the excerpt
only. Complexes are abstract: a finite down-closed family of nonempty finite sets of natural
number vertices. Cochains are functions on the faces of a fixed dimension, valued in `ZMod 2`.
-/

namespace ReaderC

noncomputable section

/-- An abstract finite simplicial complex on the vertex type `ℕ`: a finite family of nonempty
finite vertex sets, closed under passing to nonempty subsets. -/
structure FinComplex where
  faces : Finset (Finset ℕ)
  faces_nonempty : ∀ σ ∈ faces, σ.Nonempty
  down_closed : ∀ σ ∈ faces, ∀ τ : Finset ℕ, τ.Nonempty → τ ⊆ σ → τ ∈ faces

namespace FinComplex

/-- `Y(i)`: the faces with `i + 1` vertices. -/
def faceSet (Y : FinComplex) (i : ℕ) : Finset (Finset ℕ) :=
  Y.faces.filter (fun σ => σ.card = i + 1)

/-- Cochains of dimension `i`: functions from `Y(i)` to `𝔽₂ = ZMod 2`. -/
abbrev cochain (Y : FinComplex) (i : ℕ) : Type := ↥(Y.faceSet i) → ZMod 2

/-- Pure `s`-dimensional: there is an `s`-face, every face has at most `s + 1` vertices, and
every face lies in an `s`-face. -/
def IsPure (Y : FinComplex) (s : ℕ) : Prop :=
  (∃ σ ∈ Y.faces, σ.card = s + 1) ∧
    ∀ σ ∈ Y.faces, σ.card ≤ s + 1 ∧ ∃ τ ∈ Y.faces, τ.card = s + 1 ∧ σ ⊆ τ

/-- The weight `w_i^Y(σ) = #{τ ∈ Y(s) : σ ⊆ τ} / (binom(s+1, i+1) · |Y(s)|)` for a pure
`s`-dimensional complex. Division is only meaningful when `|Y(s)| ≥ 1`, which holds for pure
`s`-dimensional complexes (the defining hypothesis of `IsPure` gives an `s`-face). -/
def weight (Y : FinComplex) (s i : ℕ) (σ : Finset ℕ) : ℝ :=
  (((Y.faceSet s).filter (fun τ => σ ⊆ τ)).card : ℝ) /
    ((Nat.choose (s + 1) (i + 1) : ℝ) * ((Y.faceSet s).card : ℝ))

/-- The norm `‖f‖_{Y,i} = Σ_{σ ∈ Y(i), f σ ≠ 0} w_i^Y(σ)` for weights of the pure dimension `s`. -/
def cnorm (Y : FinComplex) (s i : ℕ) (f : cochain Y i) : ℝ :=
  ∑ σ : ↥(Y.faceSet i), if f σ ≠ 0 then weight Y s i (σ : Finset ℕ) else 0

/-- The coboundary `(δ_i f)(τ) = Σ_{σ ⊂ τ, |σ| = i+1} f(σ)` for `τ ∈ Y(i+1)`, in `𝔽₂`. -/
def cobound (Y : FinComplex) (i : ℕ) (f : cochain Y i) : cochain Y (i + 1) :=
  fun τ => ∑ σ : ↥(Y.faceSet i), if (σ : Finset ℕ) ⊆ (τ : Finset ℕ) then f σ else 0

/-- `B^i`: `B^0` is the constant functions, and `B^{k+1} = im δ_k`. -/
def cobBoundary (Y : FinComplex) : (i : ℕ) → Set (cochain Y i)
  | 0 => {g | ∃ c : ZMod 2, ∀ σ, g σ = c}
  | k + 1 => {g | ∃ f : cochain Y k, cobound Y k f = g}

/-- `dist_{Y,i}(f, A) = min_{a ∈ A} ‖f - a‖_{Y,i}`, as a set infimum. The infimum is a minimum
here: `A` contains `0` (both `B^0` and each `im δ` contain zero) and norms are nonnegative. -/
def cdist (Y : FinComplex) (s i : ℕ) (f : cochain Y i) (A : Set (cochain Y i)) : ℝ :=
  sInf ((fun a => cnorm Y s i (f - a)) '' A)

/-- Connectedness: any two vertices are joined by a chain of edges of `Y`. -/
def IsConnectedComplex (Y : FinComplex) : Prop :=
  ∀ u v : ℕ, ({u} : Finset ℕ) ∈ Y.faces → ({v} : Finset ℕ) ∈ Y.faces →
    Relation.ReflTransGen (fun a b : ℕ => ({a, b} : Finset ℕ) ∈ Y.faces) u v

/-- Every vertex belongs to at most `D` faces of dimension `d`. -/
def DegreeBound (Y : FinComplex) (D d : ℕ) : Prop :=
  ∀ v : ℕ, ((Y.faceSet d).filter (fun τ => v ∈ τ)).card ≤ D

end FinComplex

open FinComplex

/-- The family property used in Theorem 1.1: the complexes `X m` are pure `d`-dimensional,
connected, with vertex degree at most `D` in dimension `d`, have `|X_m(0)| → ∞`, and satisfy
the coboundary inequality in every degree `i < d` with constant `ε`, for all `m`, `i`, `f`. -/
def FamilyOK (d D : ℕ) (ε : ℝ) (X : ℕ → FinComplex) : Prop :=
  0 < ε ∧
  (∀ m, (X m).IsPure d ∧ (X m).IsConnectedComplex ∧ (X m).DegreeBound D d) ∧
  Filter.Tendsto (fun m => ((X m).faceSet 0).card) Filter.atTop Filter.atTop ∧
  ∀ m : ℕ, ∀ i : ℕ, i < d → ∀ f : cochain (X m) i,
    ε * cdist (X m) d i f (cobBoundary (X m) i) ≤ cnorm (X m) d (i + 1) (cobound (X m) i f)

/-- Theorem 1.1: for every `d ≥ 3`, there are `D`, `ε`, and a sequence `X_m` with the
properties in `FamilyOK`, the constants independent of `m`, `i`, `f`. -/
theorem reading_thm1_1 :
    ∀ d : ℕ, 3 ≤ d → ∃ (D : ℕ) (ε : ℝ) (X : ℕ → FinComplex), FamilyOK d D ε X := sorry

/-- The abstract's last sentence: bounded-degree `𝔽₂` coboundary expanders exist in every
positive dimension, with the same definition as in Theorem 1.1 (for dimension `s`, the
coboundary inequality is required in every degree `i < s`). -/
theorem reading_abstract_every_positive_dimension :
    ∀ s : ℕ, 1 ≤ s → ∃ (D : ℕ) (ε : ℝ) (X : ℕ → FinComplex), FamilyOK s D ε X := sorry

/-! Comment block: choices and ambiguities.

* Complex. The complex is abstract: `FinComplex` is a `Finset (Finset ℕ)` of faces, nonempty and
  down-closed under nonempty subsets. Mathlib's `Geometry.SimplicialComplex` is geometric
  (faces are simplices in a Euclidean space), and the statement is combinatorial, so the
  abstract version is the faithful choice. The vertex type is `ℕ`; since each complex is a
  finite `Finset`, only finitely many vertices occur, and the family `X : ℕ → FinComplex`
  supplies arbitrarily large complexes.
* Dimension. `Y(i)` is the set of faces with `i + 1` vertices, as in the excerpt. Pureness
  `IsPure Y s` says there is an `s`-face, all faces have at most `s + 1` vertices, and every
  face lies in an `s`-face. This is "pure `s`-dimensional" as the excerpt defines purity.
* Weights. `weight Y s i σ` is the excerpt's formula with `s` the pure dimension, passed
  explicitly. Division is by `binom(s+1, i+1) · |Y(s)|`, which is positive for pure `s`-dimensional
  complexes with `i ≤ s`; for `i > s` the binomial is zero and the value is junk (`x / 0 = 0`).
  Every use in the statements has `i ≤ s` (`i + 1 ≤ d` for the norm at `i + 1`, and `i < d`
  for the norm at `i`), so junk values never reach a statement.
* Norm. `cnorm Y s i f` sums the weights of the `i`-faces where `f` is nonzero; it is a finite
  sum over the subtype `↥(Y.faceSet i)`.
* Coboundary. `cobound Y i f τ` sums `f σ` over the `i`-faces `σ ⊆ τ`, computed in `ZMod 2`
  (the sum is in `𝔽₂`, since the summand values are in `ZMod 2`).
* `B^i`. `cobBoundary Y 0` is the set of constant cochains; `cobBoundary Y (k+1)` is the image of
  `cobound Y k`. Matching on `0` and `k + 1` avoids `ℕ` subtraction.
* Distance. `cdist` is `sInf` of the set of norms `‖f - a‖` over `a ∈ A`. The set is nonempty
  (since `0 ∈ A` for all `A = cobBoundary`) and bounded below by `0` (norms are sums of
  nonnegative reals), so `sInf` is the minimum, not a junk value.
* Connectedness. `IsConnectedComplex Y` says any two vertices are joined by a chain of edges
  (`{a, b} ∈ faces`), i.e. the 1-skeleton is connected. For pure complexes of dimension
  `s ≥ 1` this is equivalent to connectedness of the complex. We do not use Mathlib's
  `SimpleGraph.Connected` because the vertex type `ℕ` is infinite and the graph would be
  disconnected by unused vertices.
* Degree bound. `DegreeBound Y D d`: every vertex lies in at most `D` faces of dimension `d`
  (faces with `d + 1` vertices, as `faceSet d`).
* `|X_m(0)| → ∞`. `((X m).faceSet 0).card` is the number of vertices, tending to infinity.
  Cardinalities are finite here (finite complexes), so no `Nat.card` junk occurs.
* Quantifiers. In `FamilyOK`, `D`, `ε`, and the sequence `X` are fixed before `m`, `i`, `f`, as
  the excerpt requires ("the constants are independent of m, i, and f").
* Theorem 1.1 asks for `d ≥ 3`, and the abstract's last sentence is stated for every `s ≥ 1`.
  For `s = 1` and `s = 2` I take "coboundary expander" to mean exactly the same `FamilyOK`
  property in that dimension (the excerpt cites the graph and two-dimensional results without
  restating them); the statement is then the abstract's claim, read with that definition.
* `ε * cdist ... ≤ cnorm ...` is the excerpt's `‖δ_i f‖ ≥ ε dist(f, B^i)`, rewritten to avoid
  division.
* Real arithmetic only: no decimals or fractions in the module doc, no `Real.log`, no `rpow`.
-/

end

end ReaderC
end WrapC

