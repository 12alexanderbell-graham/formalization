import Mathlib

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
