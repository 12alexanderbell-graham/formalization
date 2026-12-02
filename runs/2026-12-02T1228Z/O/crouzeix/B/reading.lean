import Mathlib

open Matrix Filter Topology
open scoped Kronecker

universe u

namespace ReaderB

set_option warn.classDefReducibility false

/-! Reader B, O110: the complete Crouzeix conjecture (direct paper and complete paper). -/

/-! ## Matrices -/

section Mat

/-- The operator norm of a square complex matrix for the Euclidean (l2) norms on both sides, i.e.
the norm of the associated continuous linear map of `EuclideanSpace ℂ ι`. -/
noncomputable def opn {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M‖

/-- `W(A) = {u* A u : u*u = 1}`. -/
def numRange {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Set ℂ :=
  {z | ∃ u : Fin n → ℂ, star u ⬝ᵥ u = 1 ∧ z = star u ⬝ᵥ (A *ᵥ u)}

/-- `P(z) = ∑_{k ≤ d} z^k B_k` for the coefficient list `B : Fin (d+1) → M_m(ℂ)`. -/
def polyAt {m d : ℕ} (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (z : ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  ∑ k : Fin (d + 1), z ^ (k : ℕ) • B k

/-- `P[A] = ∑_k A^k ⊗ B_k`, Kronecker product with the base `A` first: rows and columns are indexed
by `Fin n × Fin m`, base index first. -/
def polyOp {n m d : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
  ∑ k : Fin (d + 1), (A ^ (k : ℕ)) ⊗ₖ B k

/-- `M` is the maximum of `F` over the set `S`: attained, and an upper bound.  This replaces
`sSup`/`max` (which have junk values on empty or unbounded sets) by a relation. -/
def MaxValue (S : Set ℂ) (F : ℂ → ℝ) (M : ℝ) : Prop :=
  (∃ z ∈ S, F z = M) ∧ ∀ z ∈ S, F z ≤ M

/-- The complete Crouzeix conjecture, matrix formulation: constant two, uniformly in `n`, `m`, `d`. -/
def CompleteCrouzeixConjecture : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (A : Matrix (Fin n) (Fin n) ℂ) (d : ℕ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (M : ℝ),
    MaxValue (numRange A) (fun z => opn (polyAt B z)) M → opn (polyOp A B) ≤ 2 * M

/-- "The constant two cannot be decreased uniformly over `n, m, d`": for every `c < 2` some
instance has `‖P[A]‖ > c * max`. -/
def ConstantTwoSharp : Prop :=
  ∀ c : ℝ, c < 2 → ∃ (n m : ℕ) (_ : 0 < n) (_ : 0 < m) (A : Matrix (Fin n) (Fin n) ℂ) (d : ℕ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (M : ℝ),
    MaxValue (numRange A) (fun z => opn (polyAt B z)) M ∧ c * M < opn (polyOp A B)

/-- `W(A)` is compact, convex and contains the spectrum. -/
theorem reading_numRange_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    IsCompact (numRange A) ∧ Convex ℝ (numRange A) ∧ spectrum ℂ A ⊆ numRange A := sorry

/-- The maximum over `W(A)` exists (nonempty compact set, continuous function). -/
theorem reading_matrix_max_exists {n m d : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) :
    ∃ M, MaxValue (numRange A) (fun z => opn (polyAt B z)) M := sorry

/-- Direct paper, Theorem, inequality (eq:main). -/
theorem reading_direct_main (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (A : Matrix (Fin n) (Fin n) ℂ)
    (d : ℕ) (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (M : ℝ)
    (hM : MaxValue (numRange A) (fun z => opn (polyAt B z)) M) :
    opn (polyOp A B) ≤ 2 * M := sorry

/-- Direct paper, Theorem, second sentence: the constant two cannot be decreased uniformly. -/
theorem reading_direct_sharp : ConstantTwoSharp := sorry

/-- Direct paper, abstract, first sentence (the same inequality, all finite base and coefficient
dimensions). -/
theorem reading_direct_abstract_first : CompleteCrouzeixConjecture := sorry

/-- Direct paper, abstract, second sentence: the matrix conjecture holds, including matrices whose
numerical range is a point or a line segment. -/
theorem reading_direct_abstract_second :
    CompleteCrouzeixConjecture ∧
    ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (A : Matrix (Fin n) (Fin n) ℂ) (d : ℕ)
      (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (M : ℝ),
      ((∃ z, numRange A = {z}) ∨ (∃ a b : ℂ, a ≠ b ∧ numRange A = segment ℝ a b)) →
      MaxValue (numRange A) (fun z => opn (polyAt B z)) M → opn (polyOp A B) ≤ 2 * M := sorry

/-- Complete paper, matrix Corollary, first sentence. -/
theorem reading_complete_matrix_cor_first (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin n) ℂ) (d : ℕ) (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (M : ℝ)
    (hM : MaxValue (numRange A) (fun z => opn (polyAt B z)) M) :
    opn (polyOp A B) ≤ 2 * M := sorry

/-- Complete paper, matrix Corollary, "The constant is independent of both matrix sizes and the
degree": one real constant works for all sizes and degrees, and it is `2`. -/
theorem reading_complete_matrix_cor_independent :
    ∃ C : ℝ, C = 2 ∧ ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (A : Matrix (Fin n) (Fin n) ℂ) (d : ℕ)
      (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (M : ℝ),
      MaxValue (numRange A) (fun z => opn (polyAt B z)) M → opn (polyOp A B) ≤ C * M := sorry

/-- Complete paper, matrix Corollary, "No smaller constant holds uniformly over these choices". -/
theorem reading_complete_matrix_cor_sharp : ConstantTwoSharp := sorry

end Mat

/-! ## Bounded operators on a complex Hilbert space -/

section Hil

/-- `W(A) = {⟨x, A x⟩ : ‖x‖ = 1}` (Mathlib's inner product is linear in the second slot). -/
def numRangeH {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : H →L[ℂ] H) : Set ℂ :=
  {z | ∃ x : H, ‖x‖ = 1 ∧ z = inner ℂ x (A x)}

/-- `H ⊗ ℂ^m`, as `m` orthogonal copies of `H` (the Hilbert space direct sum, `ℓ²`-norm). -/
abbrev TensorC (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (m : ℕ) :=
  PiLp 2 (fun _ : Fin m => H)

/-- The operator `∑_{i,j} T_{ij} ⊗ E_{ij}` on `H ⊗ ℂ^m`, base first: `(x_j)_j ↦ (∑_j T_{ij} x_j)_i`. -/
noncomputable def blockOp {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {m : ℕ}
    (T : Fin m → Fin m → (H →L[ℂ] H)) (x : TensorC H m) : TensorC H m :=
  WithLp.toLp 2 (fun i => ∑ j, T i j (WithLp.ofLp x j))

/-- `P[A] = ∑_k A^k ⊗ B_k`; since `(A^k ⊗ B_k)(x ⊗ e_j) = ∑_i (B_k)_{ij} A^k x ⊗ e_i`, its
`(i,j)` block is `∑_k (B_k)_{ij} A^k`. -/
noncomputable def polyOpH {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {m d : ℕ}
    (A : H →L[ℂ] H) (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (x : TensorC H m) : TensorC H m :=
  blockOp (fun i j => ∑ k : Fin (d + 1), B k i j • A ^ (k : ℕ)) x

/-- `‖f‖ ≤ c` as an operator-norm bound for a map `f` (it is linear and continuous in all uses). -/
def OpNormLE {E : Type*} [NormedAddCommGroup E] (f : E → E) (c : ℝ) : Prop :=
  ∀ x, ‖f x‖ ≤ c * ‖x‖

/-- The Hilbert-space complete Crouzeix statement, no separability: for every complex Hilbert
space, bounded `A`, `m`, `d`, `B`, and every nonnegative upper bound `c` of `‖P(z)‖` on `W(A)`,
`‖P[A]‖ ≤ 2c`.  For `W(A) ≠ ∅` this is `‖P[A]‖ ≤ 2 sup`; for `H = {0}` it is `0 ≤ 0`. -/
def HilbertCompleteCrouzeix : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (m d : ℕ) (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (c : ℝ), 0 ≤ c →
    (∀ z ∈ numRangeH A, opn (polyAt B z) ≤ c) → OpNormLE (polyOpH A B) (2 * c)

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Complete paper, abstract, first sentence (and "No separability assumption is needed": `H` is
an arbitrary complex Hilbert space of any universe level `u`, any dimension). -/
theorem reading_complete_abstract_first : HilbertCompleteCrouzeix.{u} := sorry

/-- Corollary (Hilbert), `K` compact, convex, contains the spectrum, for `H ≠ {0}`. -/
theorem reading_hilbert_K [Nontrivial H] (A : H →L[ℂ] H) :
    IsCompact (closure (numRangeH A)) ∧ Convex ℝ (closure (numRangeH A)) ∧
    spectrum ℂ A ⊆ closure (numRangeH A) := sorry

/-- Corollary (Hilbert), eq:hilbert-polynomial, the supremum over `W(A)` written as a least upper
bound (`IsLUB`, no `sSup`), `H ≠ {0}`. -/
theorem reading_hilbert_polynomial_sup [Nontrivial H] (A : H →L[ℂ] H) (m d : ℕ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (s : ℝ)
    (hs : IsLUB ((fun z => opn (polyAt B z)) '' numRangeH A) s) :
    OpNormLE (polyOpH A B) (2 * s) := sorry

/-- Corollary (Hilbert), eq:hilbert-polynomial, the maximum over `K = closure W(A)`. -/
theorem reading_hilbert_polynomial_max [Nontrivial H] (A : H →L[ℂ] H) (m d : ℕ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (M : ℝ)
    (hM : MaxValue (closure (numRangeH A)) (fun z => opn (polyAt B z)) M) :
    OpNormLE (polyOpH A B) (2 * M) := sorry

/-- Corollary (Hilbert): `sup_{W(A)} = max_K` (the equality inside eq:hilbert-polynomial). -/
theorem reading_hilbert_sup_eq_max [Nontrivial H] (A : H →L[ℂ] H) (m d : ℕ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (s : ℝ) :
    IsLUB ((fun z => opn (polyAt B z)) '' numRangeH A) s ↔
      MaxValue (closure (numRangeH A)) (fun z => opn (polyAt B z)) s := sorry

/-- Corollary (Hilbert), the degenerate case `H = {0}`: every evaluation is zero (`0 ≤ 0`). -/
theorem reading_hilbert_trivial_space [Subsingleton H] (A : H →L[ℂ] H) (m d : ℕ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) :
    numRangeH A = ∅ ∧ ∀ x, polyOpH A B x = 0 := sorry

/-- Corollary (Hilbert): optimality of the constant two over all Hilbert spaces, `m`, `d`, `B`. -/
theorem reading_hilbert_sharp :
    ∀ c : ℝ, c < 2 → ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (_ : Nontrivial H) (A : H →L[ℂ] H) (m d : ℕ)
      (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (M : ℝ),
      MaxValue (closure (numRangeH A)) (fun z => opn (polyAt B z)) M ∧
      ∃ x : TensorC H m, c * M * ‖x‖ < ‖polyOpH A B x‖ := sorry

/-! ### Rational extension -/

/-- Rational functional calculus: entries `p_{ij}(A) q_{ij}(A)⁻¹` (`Ring.inverse` is junk only for
non-units; units are guaranteed below when `q_{ij}` has no zero on `K`). -/
noncomputable def rationalOp {m : ℕ} (A : H →L[ℂ] H) (p q : Fin m → Fin m → Polynomial ℂ)
    (x : TensorC H m) : TensorC H m :=
  blockOp (fun i j => Polynomial.aeval A (p i j) * Ring.inverse (Polynomial.aeval A (q i j))) x

/-- The matrix value `F(z) = (p_{ij}(z) / q_{ij}(z))`. -/
noncomputable def ratAt {m : ℕ} (p q : Fin m → Fin m → Polynomial ℂ) (z : ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => (p i j).eval z / (q i j).eval z

/-- The denominators are invertible operators when they have no zero on `K`. -/
theorem reading_rational_denominators_units [Nontrivial H] (A : H →L[ℂ] H) {m : ℕ}
    (q : Fin m → Fin m → Polynomial ℂ)
    (hq : ∀ i j, ∀ z ∈ closure (numRangeH A), (q i j).eval z ≠ 0) :
    ∀ i j, IsUnit (Polynomial.aeval A (q i j)) := sorry

/-- Corollary (Hilbert): `K` is a complete 2-spectral set, rational form.  Every entry is `p/q`
with `q` zero-free on `K`; every rational function whose poles are outside `K` is of this form
(reduced fraction). -/
theorem reading_hilbert_rational [Nontrivial H] (A : H →L[ℂ] H) {m : ℕ}
    (p q : Fin m → Fin m → Polynomial ℂ)
    (hq : ∀ i j, ∀ z ∈ closure (numRangeH A), (q i j).eval z ≠ 0) (M : ℝ)
    (hM : MaxValue (closure (numRangeH A)) (fun z => opn (ratAt p q z)) M) :
    OpNormLE (rationalOp A p q) (2 * M) := sorry

/-! ### Holomorphic extension (partial) -/

/-- A cycle of finitely many weighted circles `(center, radius, integer weight)`; this is the only
kind of contour I could write down with Mathlib (circle integrals). -/
abbrev CircleCycle := List (ℂ × ℝ × ℤ)

/-- Winding number of the cycle about a point not on its circles. -/
noncomputable def windingSum (cyc : CircleCycle) (w : ℂ) : ℤ :=
  (cyc.map fun t => if dist w t.1 < t.2.1 then t.2.2 else 0).sum

/-- Dunford integral `f(A) = (1 / (2 π i)) ∑ n_t ∮_{C_t} f(z) (z - A)⁻¹ dz`. -/
noncomputable def dunford (cyc : CircleCycle) (f : ℂ → ℂ) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  (1 / (2 * Real.pi * Complex.I)) •
    (cyc.map fun t => (t.2.2 : ℂ) •
      circleIntegral (fun z => f z • Ring.inverse (z • (1 : H →L[ℂ] H) - A)) t.1 t.2.1).sum

/-- Corollary (Hilbert), eq:hilbert-holomorphic, in the part I can state: `U` open containing `K`,
`F` entrywise holomorphic on `U`, and `f_{ij}(A)` given by the Dunford integral over a cycle of
circles in `U` minus the spectrum, with winding number `1` on the spectrum and `0` outside `U`.
(General cycles, and the existence of such a circle cycle for every `U`, are not captured.) -/
theorem reading_hilbert_holomorphic [Nontrivial H] (A : H →L[ℂ] H) {m : ℕ}
    (U : Set ℂ) (hU : IsOpen U) (hKU : closure (numRangeH A) ⊆ U)
    (F : ℂ → Matrix (Fin m) (Fin m) ℂ) (hF : ∀ i j, DifferentiableOn ℂ (fun z => F z i j) U)
    (cyc : CircleCycle) (hpos : ∀ t ∈ cyc, 0 < t.2.1)
    (hcyc : ∀ t ∈ cyc, ∀ z, dist z t.1 = t.2.1 → z ∈ U ∧ z ∉ spectrum ℂ A)
    (hspec : ∀ w ∈ spectrum ℂ A, windingSum cyc w = 1)
    (hout : ∀ w, w ∉ U → windingSum cyc w = 0) (M : ℝ)
    (hM : MaxValue (closure (numRangeH A)) (fun z => opn (F z)) M) :
    OpNormLE (blockOp (fun i j => dunford cyc (fun z => F z i j) A)) (2 * M) := sorry

end Hil

end ReaderB

/-
AMBIGUITIES AND CHOICES (reader B, crouzeix)

Matrices: `Matrix (Fin n) (Fin n) ℂ`, positive sizes assumed as hypotheses `0 < n`, `0 < m`.
`W(A)` is `{star u ⬝ᵥ A *ᵥ u | star u ⬝ᵥ u = 1}` on `Fin n → ℂ`. The Kronecker product is
`Matrix.kroneckerMap`'s notation `⊗ₖ` with rows/columns indexed by `Fin n × Fin m`, base first
(`A ⊗ₖ B` has entry `(i,j),(i',j') = A i i' * B j j'`). Its operator norm `opn` is the norm of
`Matrix.toEuclideanCLM`, which is the l2 operator norm on `EuclideanSpace ℂ (Fin n × Fin m)`, and so
the Hilbert tensor product norm. Same `opn` is used for `P(z)` (indexed by `Fin m`).

Polynomials: coefficients `B : Fin (d+1) → M_m(ℂ)`, so degree at most `d` and no ℕ subtraction;
`z ^ (k : ℕ)` with `k : Fin (d+1)` cast.

Maximum over `W(A)`: `MaxValue S F M`: `M` is attained on `S` and bounds `F` on `S` (no `sSup`,
no `max`, no junk on empty sets). Existence is a separate theorem (`W(A)` nonempty compact for
`n > 0`). In the matrix theorems the hypothesis is `MaxValue ... M`, so the empty case (`n = 0`)
is vacuous and excluded by `0 < n` anyway.

"Cannot be decreased uniformly": for each `c < 2` there is an instance with `c * M < ‖P[A]‖`
(`M` the maximum). Instances with `M = 0` are allowed by the statement but they only help the
statement when `‖P[A]‖ > 0`, which for `c * 0 = 0` is the right reading of failure of `≤ c M`.

Hilbert space: `H : Type u` with `NormedAddCommGroup`, `InnerProductSpace ℂ`, `CompleteSpace`; no
separability, universe polymorphic. `W(A) = {inner x (A x) | ‖x‖ = 1}` (Mathlib's inner product is
conjugate-linear in the first slot, so `inner x (A x)` is the paper's `⟨x, Ax⟩` for either
convention up to the conjugation convention of the text, which does not change the set's
properties; the paper writes `⟨x,Ax⟩`, I use the same order). `K = closure W(A)`.

Tensor product `H ⊗ ℂ^m`: Mathlib has no Hilbert tensor product used here, so `H ⊗ ℂ^m` is
`PiLp 2 (Fin m → H)` (canonically isomorphic, base first), and `P[A]` is the operator whose `(i,j)`
block is `∑_k (B_k)_{ij} A^k`. This equals `∑ A^k ⊗ B_k`, but I did not prove that; it is
a modelling step. The operator norm `‖P[A]‖` is `OpNormLE (polyOpH A B) c`: `‖P[A] x‖ ≤ c * ‖x‖` for
all `x`. Since `P[A]` is linear and bounded, `‖P[A]‖ ≤ c` is equivalent, and the infimum is never
used.

Supremum over `W(A)`: statements use `IsLUB` (least upper bound of the image of a nonempty set) for
`H ≠ {0}`, avoiding `sSup`; `HilbertCompleteCrouzeix` instead uses all nonnegative upper bounds `c`,
which also covers `H = {0}` where `W = ∅` and every evaluation is zero ("supremum over the empty
set defined to be 0", giving `0 ≤ 0`). `reading_hilbert_sup_eq_max` says the least upper bound over
`W(A)` equals the maximum over `K`.

Optimality in the Hilbert case: for `c < 2` an instance on a (nontrivial) `Type` Hilbert space with
`c * M * ‖x‖ < ‖P[A] x‖` for some `x`, with `M` the maximum over `K`.

Holomorphic extension: Mathlib has no holomorphic functional calculus for non-normal operators.
I wrote the Dunford integral over finite weighted circle cycles (`circleIntegral`, resolvent via
`Ring.inverse`, whose junk value 0 on non-units never matters because the circles avoid the
spectrum by hypothesis). The hypotheses (cycle in `U \ spec A`, winding number 1 on the spectrum,
0 off `U`) are the usual Cauchy conditions. Not stated: arbitrary rectifiable cycles; that such a
circle cycle exists for every open `U ⊇ K` (it does not in general); independence of the cycle;
the full "holomorphic near `K`" statement. I also did not state the uniqueness or that the Dunford
integral agrees with the rational calculus.

Rational extension: entries `p_ij/q_ij` with `q_ij` zero-free on `K`, evaluation `p(A) * q(A)⁻¹`
with `Ring.inverse`; `IsUnit` is separately stated so the junk value is not used.
`ratAt` uses division with `/0 = 0` but only on `K`, where denominators are nonzero. The statement
"complete 2-spectral set" is the rational statement for every `m` (and polynomials as the special
case `q = 1`).

Abstract sentences of the complete paper beyond the first two (conformal map, condition number,
boundary density) are not stated.
-/
