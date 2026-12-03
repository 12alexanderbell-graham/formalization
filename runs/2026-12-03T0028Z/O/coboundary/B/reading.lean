import Mathlib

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
