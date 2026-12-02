import Mathlib

/-!
# Reader A: O96, elementary positivity of chromatic quasisymmetric functions

Blind reading of the introduction: natural unit interval graphs, proper colorings, the
chromatic quasisymmetric function as a formal power series in the variables `x_1, x_2, …`
with coefficients in `ℤ[q]`, the elementary symmetric functions, `D_G^0`, `ginv_G`, the main
theorem (with the procedure `θ_G` rendered as a computable function), its "in particular",
and the path example.

Indexing: the vertex set `[n] = {1, …, n}` is `Fin n` (vertex `i + 1` of the text is `i`),
and the variables are indexed by positive naturals `ℕ+` exactly as in the text.
-/

namespace ReaderA

open Classical

/-! ## Natural unit interval graphs -/

/-- The data `h` of the text, shifted to `Fin n`: weakly increasing with `i ≤ h(i)`
(`h(i) ≤ n` is automatic for values in `Fin n`). -/
def IsNUIGData {n : ℕ} (h : Fin n → Fin n) : Prop :=
  Monotone h ∧ ∀ i, i ≤ h i

/-- The natural unit interval graph of `h`: edges `{i, j}` with `i < j ≤ h(i)`. -/
def nuiGraph {n : ℕ} (h : Fin n → Fin n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun i j => i < j ∧ j ≤ h i)

/-! ## Proper colorings and the chromatic quasisymmetric function -/

/-- A coloring `f : [n] → ℕ_{>0}` is proper if adjacent vertices get distinct colors. -/
def IsProper {n : ℕ} (h : Fin n → Fin n) (f : Fin n → ℕ+) : Prop :=
  ∀ a b, (nuiGraph h).Adj a b → f a ≠ f b

/-- `asc_G(f) = #{{a,b} ∈ E(G) : a < b, f(a) < f(b)}`, counted as ordered pairs `a < b`. -/
noncomputable def asc {n : ℕ} (h : Fin n → Fin n) (f : Fin n → ℕ+) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun ab => ab.1 < ab.2 ∧ (nuiGraph h).Adj ab.1 ab.2 ∧ f ab.1 < f ab.2)).card

/-- The exponent vector of the monomial `∏_a x_{f(a)}`. -/
noncomputable def content {n : ℕ} (f : Fin n → ℕ+) : ℕ+ →₀ ℕ :=
  ∑ a, Finsupp.single (f a) 1

/-- The colorings with given content `α`: a finite set, since such a coloring takes values in
`supp α`. -/
noncomputable def coloringsWithContent (n : ℕ) (α : ℕ+ →₀ ℕ) : Finset (Fin n → ℕ+) :=
  (Fintype.piFinset (fun _ : Fin n => α.support)).filter (fun f => content f = α)

/-- `χ_G(X;q) = ∑_{f proper} q^{asc_G(f)} ∏_a x_{f(a)}` as a formal power series in the
variables `x_i` (`i ∈ ℕ+`) over `ℤ[q]`: the coefficient of `x^α` is the sum of `q^{asc(f)}`
over proper `f` of content `α` (a finite sum). -/
noncomputable def chi {n : ℕ} (h : Fin n → Fin n) : MvPowerSeries ℕ+ (Polynomial ℤ) :=
  fun α => ∑ f ∈ (coloringsWithContent n α).filter (fun f => IsProper h f),
    (Polynomial.X : Polynomial ℤ) ^ asc h f

/-! ## Elementary symmetric functions -/

/-- `e_k = ∑_{i_1 < ⋯ < i_k} x_{i_1} ⋯ x_{i_k}`: the coefficient of `x^α` is `1` if `α` is
the indicator of a `k`-element set of variables and `0` otherwise. -/
noncomputable def elem (k : ℕ) : MvPowerSeries ℕ+ (Polynomial ℤ) :=
  fun α => if α.support.card = k ∧ ∀ i ∈ α.support, α i = 1 then 1 else 0

/-- `e_λ = ∏_i e_{λ_i}` for a multiset of parts. -/
noncomputable def elemMultiset (parts : Multiset ℕ) : MvPowerSeries ℕ+ (Polynomial ℤ) :=
  (parts.map elem).prod

/-- `e_λ` for a partition `λ ⊢ n`. -/
noncomputable def elemPartition {n : ℕ} (lam : Nat.Partition n) :
    MvPowerSeries ℕ+ (Polynomial ℤ) :=
  elemMultiset lam.parts

/-! ## Permutation statistics -/

/-- `D_G^0`: permutations (one-line notation `σ_i = σ i`) such that every adjacent descent
`σ_i > σ_{i+1}` is an edge. -/
noncomputable def D0 {n : ℕ} (h : Fin n → Fin n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun σ => ∀ (i : ℕ) (hi : i + 1 < n),
    σ ⟨i + 1, hi⟩ < σ ⟨i, by omega⟩ → (nuiGraph h).Adj (σ ⟨i, by omega⟩) (σ ⟨i + 1, hi⟩))

/-- `ginv_G(σ) = #{(i,j) : i < j, σ_i > σ_j, {σ_i, σ_j} ∈ E(G)}`. -/
noncomputable def ginv {n : ℕ} (h : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun ij => ij.1 < ij.2 ∧ σ ij.2 < σ ij.1 ∧ (nuiGraph h).Adj (σ ij.1) (σ ij.2))).card

/-! ## Encodings for the procedure -/

/-- The input `h` as the list `[h(1), …, h(n)]` of the text (values in `1..n`). -/
def hList {n : ℕ} (h : Fin n → Fin n) : List ℕ := List.ofFn (fun i => (h i : ℕ) + 1)

/-- The input `σ` as its one-line notation `[σ_1, …, σ_n]` (values in `1..n`). -/
def permList {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ := List.ofFn (fun i => (σ i : ℕ) + 1)

/-! ## The main theorem -/

/-- Main theorem (identity main:witness).  The "deterministic terminating procedure" is a
single function `θ`, computable in Mathlib's sense (`Computable₂`), taking the encoded graph
`[h(1), …, h(n)]` and the one-line notation of `σ`, and returning the list of parts of a
partition of `n` (positive parts summing to `n`); uniformly in `n` and `G`. -/
theorem reading_main :
    ∃ θ : List ℕ → List ℕ → List ℕ, Computable₂ θ ∧
      ∀ (n : ℕ) (h : Fin n → Fin n), IsNUIGData h →
        (∀ σ ∈ D0 h, (∀ k ∈ θ (hList h) (permList σ), 0 < k) ∧
            (θ (hList h) (permList σ)).sum = n) ∧
        chi h = ∑ σ ∈ D0 h,
          ((Polynomial.X : Polynomial ℤ) ^ ginv h σ) •
            elemMultiset (θ (hList h) (permList σ) : Multiset ℕ) := sorry

/-- "In particular every elementary coefficient of `χ_G(X;q)` belongs to `ℕ[q]`": there is an
expansion `χ_G = ∑_{λ ⊢ n} c_λ e_λ` with `c_λ ∈ ℕ[q]`, and every expansion
`χ_G = ∑_{λ ⊢ n} d_λ e_λ` over `ℤ[q]` has all coefficients of every `d_λ` nonnegative. -/
theorem reading_in_particular (n : ℕ) (h : Fin n → Fin n) (hh : IsNUIGData h) :
    (∃ c : Nat.Partition n → Polynomial ℕ,
        chi h = ∑ lam, (Polynomial.map (Nat.castRingHom ℤ) (c lam)) • elemPartition lam) ∧
    ∀ d : Nat.Partition n → Polynomial ℤ,
      chi h = ∑ lam, d lam • elemPartition lam → ∀ lam k, 0 ≤ (d lam).coeff k := sorry

/-- The path `1 — 2 — 3`, i.e. `h = (2, 3, 3)` in the text, `(1, 2, 2)` on `Fin 3`. -/
def pathH : Fin 3 → Fin 3 := ![1, 2, 2]

/-- The path example (main:path-example):
`χ_G(X;q) = q e_{(2,1)}(X) + (1 + q + q²) e_{(3)}(X)`. -/
theorem reading_path_example :
    chi pathH = (Polynomial.X : Polynomial ℤ) • elemMultiset {2, 1} +
      (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ) • elemMultiset {3} := sorry

end ReaderA

/-
Ambiguities and choices (Reader A).

1. Vertices.  `[n]` is `Fin n` with the shift `i ↦ i - 1`; this preserves order, so edges,
   descents, ascents and inversions are unchanged.  `h : Fin n → Fin n` with `Monotone h` and
   `i ≤ h i` is the text's weakly increasing integer sequence with `i ≤ h(i) ≤ n` (shifted).
   The graph is `SimpleGraph.fromRel (i < j ∧ j ≤ h i)`, i.e. `{i,j}` is an edge iff
   `i < j ≤ h(i)` for the smaller endpoint `i`.  `nuiGraph` is defined for any `h`; the
   hypotheses `IsNUIGData h` appear in the theorems.
2. Colors.  Colors are `ℕ+ = ℕ_{>0}` and variables are `x_i`, `i ∈ ℕ+`, matching the text.
3. `asc_G(f)` counts edges `{a,b}` with `a < b` and `f(a) < f(b)`; I count ordered pairs
   `(a,b)` with `a < b`, adjacent, `f a < f b`, which is the same number.
4. Formal power series.  `χ_G` lives in `MvPowerSeries ℕ+ (Polynomial ℤ)` (coefficients in
   `ℤ[q]`, `q = Polynomial.X`).  I chose `ℤ[q]` (not `ℕ[q]`) so the "elementary coefficients"
   are the usual ones of a symmetric function over a ring.  The infinite sum over proper
   colorings is defined coefficientwise: the coefficient of `x^α` is the finite sum over proper
   colorings of content `α` (such a coloring has values in `supp α`, enumerated by
   `Fintype.piFinset`), so no infinite `tsum` and no junk.  `e_k` is likewise defined by its
   coefficients (indicator functions of `k`-sets); `e_0 = 1`.  `e_λ` is a product over the
   multiset of parts.
5. `D_G^0` and `ginv_G` are read literally in one-line notation, `σ_i = σ i` (shifted).
6. Theorem / "deterministic terminating procedure".  Every Lean function is total and
   deterministic, but an arbitrary (possibly noncomputable) `θ` would only say "some
   assignment exists".  To render "procedure", `θ` is required to be `Computable₂` (Mathlib's
   partial-recursive-and-total notion) on concrete encodings: input `h` as `[h(1),…,h(n)]`,
   `σ` as `[σ_1,…,σ_n]`, output the list of parts.  One `θ` serves all `n` and all `G`
   ("uniformly in `n` and `G`").  Its values on inputs that are not valid encodings are
   unconstrained.  The output must be a partition of `n` (positive parts summing to `n`); the
   order of the parts is irrelevant since `e_λ` uses the multiset of parts.  The identity is an
   identity of formal power series in infinitely many variables, which is what
   "formal symmetric-function identity" amounts to here.  Symmetry of `χ_G` (Shareshian–Wachs)
   is not stated (it is cited, and it follows from the identity anyway).
7. "In particular": the elementary coefficients are indexed by partitions of `n` (`χ_G` is
   homogeneous of degree `n`).  I state both existence of an `ℕ[q]` expansion and that every
   `ℤ[q]` expansion has nonnegative coefficients (with infinitely many variables the
   `e_λ, λ ⊢ n` are linearly independent, so the expansion is unique and the two readings
   agree; uniqueness is not assumed, the second conjunct covers every expansion).
8. Path example: `G` = path `1 — 2 — 3`, i.e. `h = (2,3,3)`; on `Fin 3` this is `![1,2,2]`.
   `e_{(2,1)} = elemMultiset {2,1}`, `e_{(3)} = elemMultiset {3}`.  The surrounding remarks
   (monomial expansion, `D_G^0 = {123,132,213,321}` with degrees `0,1,1,2`) are not stated.
9. No junk values: no subtraction on `ℕ`, no division, no `sSup`/`sInf`, no cardinalities of
   infinite sets (all `card`s are of `Finset`s).
-/
