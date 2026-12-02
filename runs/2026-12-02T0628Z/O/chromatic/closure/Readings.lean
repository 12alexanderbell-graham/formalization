import Mathlib

/-! Target O, run 2026-12-02T0628Z: readers A, B, C of chromatic, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0628Z/O/chromatic/A/reading.lean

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

-- ===== reader B: runs/2026-12-02T0628Z/O/chromatic/B/reading.lean

namespace ReaderB

open Polynomial

/-- A natural unit interval graph on `[n]`, given by `h = (h(1), …, h(n))` weakly increasing
with `i ≤ h(i) ≤ n`. `h` is a function `ℕ → ℕ` whose values at `1..n` matter; the conditions
only constrain `1..n`. -/
structure NUIG (n : ℕ) where
  h : ℕ → ℕ
  le_h : ∀ i, 1 ≤ i → i ≤ n → i ≤ h i
  h_le : ∀ i, 1 ≤ i → i ≤ n → h i ≤ n
  mono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ n → h i ≤ h j

namespace NUIG

variable {n : ℕ}

/-- Vertices are `Fin n`; the vertex `a : Fin n` stands for the label `a.val + 1 ∈ [n]`.
Edges: `{i, j}` with `i < j ≤ h(i)` (labels), i.e. `adj a b` for `a < b`, `b+1 ≤ h(a+1)`,
symmetrized. -/
def adj (G : NUIG n) (a b : Fin n) : Prop :=
  (a < b ∧ b.val + 1 ≤ G.h (a.val + 1)) ∨ (b < a ∧ a.val + 1 ≤ G.h (b.val + 1))

/-- The sequence `[h(1), …, h(n)]`, used to encode `G` as input of a procedure. -/
def hList (G : NUIG n) : List ℕ := (List.range n).map (fun i => G.h (i + 1))

/-- A proper coloring: `f : [n] → ℕ_{>0}` with distinct values on adjacent vertices. -/
def IsProper (G : NUIG n) (f : Fin n → ℕ+) : Prop := ∀ a b, G.adj a b → f a ≠ f b

/-- `asc_G(f) = #{{a,b} ∈ E(G) : a < b, f(a) < f(b)}`. -/
noncomputable def asc (G : NUIG n) (f : Fin n → ℕ+) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun ab => ab.1 < ab.2 ∧ G.adj ab.1 ab.2 ∧ f ab.1 < f ab.2)).card

end NUIG

/-- The monomial `∏_a x_{f(a)}` as an exponent vector `ℕ+ →₀ ℕ`. -/
noncomputable def monoOf {n : ℕ} (f : Fin n → ℕ+) : ℕ+ →₀ ℕ := ∑ a : Fin n, Finsupp.single (f a) 1

/-- Formal power series in countably many variables `x_1, x_2, …` (indexed by `ℕ+`) with
coefficients in `ℕ[q]`. -/
abbrev Ser : Type := MvPowerSeries ℕ+ ℕ[X]

/-- `χ_G(X;q) = ∑_{f proper} q^{asc_G(f)} ∏_a x_{f(a)}`, defined coefficientwise: the
coefficient of the monomial `m` is `∑ q^{asc f}` over proper `f` with `∏ x_{f a} = x^m`. Every such `f`
takes values in the support of `m`, so the sum is a finite sum over
`Fintype.piFinset (fun _ => m.support)` (no `finsum`/`tsum`). -/
noncomputable def chi {n : ℕ} (G : NUIG n) : Ser := fun m => by
  classical
  exact ∑ f ∈ (Fintype.piFinset (fun _ : Fin n => m.support)).filter
      (fun f => G.IsProper f ∧ monoOf f = m), (X : ℕ[X]) ^ G.asc f

/-- `e_k(X) = ∑_{i_1 < … < i_k} x_{i_1} ⋯ x_{i_k}`, coefficientwise: the coefficient of `m`
is the number (0 or 1) of `k`-subsets `S ⊆ ℕ+` with `∏_{i∈S} x_i = x^m` (such `S` lies in the
support of `m`, so finitely many subsets are enumerated). -/
noncomputable def e (k : ℕ) : Ser := fun m => by
  classical
  exact ∑ S ∈ m.support.powersetCard k,
    if (∑ i ∈ S, Finsupp.single i 1 : ℕ+ →₀ ℕ) = m then (1 : ℕ[X]) else 0

/-- `e_λ = ∏_i e_{λ_i}` for a partition `λ`. -/
noncomputable def eLam {n : ℕ} (lam : Nat.Partition n) : Ser := (lam.parts.map e).prod

/-- `D_G^0 = {σ ∈ S_n : σ_i > σ_{i+1} ⟹ {σ_i, σ_{i+1}} ∈ E(G)}`; positions and values are
in `Fin n`. -/
def D0 {n : ℕ} (G : NUIG n) : Set (Equiv.Perm (Fin n)) :=
  {σ | ∀ i j : Fin n, j.val = i.val + 1 → σ j < σ i → G.adj (σ i) (σ j)}

/-- `ginv_G(σ) = #{(i,j) : i<j, σ_i > σ_j, {σ_i,σ_j} ∈ E(G)}`. -/
noncomputable def ginv {n : ℕ} (G : NUIG n) (σ : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun ij => ij.1 < ij.2 ∧ σ ij.2 < σ ij.1 ∧ G.adj (σ ij.1) (σ ij.2))).card

/-- The list `[σ_1, …, σ_n]` (values as natural numbers `0..n-1`, i.e. label minus one),
used to encode `σ` as input of a procedure. -/
def permList {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ := (List.finRange n).map (fun i => (σ i).val)

/-- The elementary-basis witness identity (main:witness), for an assignment `θ`
of a partition of `n` to each permutation of `D_G^0`. The sum over `D_G^0` is a finite sum
over the finite type of permutations (filtered). -/
noncomputable def WitnessIdentity {n : ℕ} (G : NUIG n)
    (θ : Equiv.Perm (Fin n) → Nat.Partition n) : Prop := by
  classical
  exact chi G = ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (· ∈ D0 G),
    MvPowerSeries.C (X ^ ginv G σ : ℕ[X]) * eLam (θ σ)

/-- Theorem 1.1: there is a computable (total, hence terminating, deterministic) function
`F` taking the encodings `[h(1),…,h(n)]` of `G` and `[σ_1,…,σ_n]` of `σ`, returning a list
which, on `σ ∈ D_G^0`, is the list of parts of a partition `θ_G(σ) ⊢ n`, such that (main:witness)
holds, uniformly in `n` and `G`. -/
theorem reading_main :
    ∃ F : List ℕ → List ℕ → List ℕ, Computable₂ F ∧
    ∃ θ : ∀ n : ℕ, NUIG n → Equiv.Perm (Fin n) → Nat.Partition n,
      (∀ (n : ℕ) (G : NUIG n) (σ : Equiv.Perm (Fin n)), σ ∈ D0 G →
        ((θ n G σ).parts : Multiset ℕ) = (F G.hList (permList σ) : Multiset ℕ)) ∧
      (∀ (n : ℕ) (G : NUIG n), WitnessIdentity G (θ n G)) := sorry

/-- "In particular every elementary coefficient of `χ_G(X;q)` belongs to `ℕ[q]`": the
expansion in the elementary basis exists with coefficients in `ℕ[q]`. -/
theorem reading_in_particular (n : ℕ) (G : NUIG n) :
    ∃ c : Nat.Partition n → ℕ[X], chi G = ∑ lam : Nat.Partition n, MvPowerSeries.C (c lam) * eLam lam :=
  sorry

/-- The graph `G` the path `1 - 2 - 3`, `h = (2, 3, 3)`. -/
def pathG : NUIG 3 where
  h := fun i => if i = 1 then 2 else 3
  le_h := by intro i h1 h2; split_ifs <;> omega
  h_le := by intro i h1 h2; split_ifs <;> omega
  mono := by intro i j h1 h2 h3; split_ifs <;> omega

/-- The path example (main:path-example): `χ_G = q e_{(2,1)} + (1+q+q²) e_{(3)}`. -/
theorem reading_path_example :
    chi pathG = MvPowerSeries.C (X : ℕ[X]) * (e 2 * e 1) +
      MvPowerSeries.C (1 + X + X ^ 2 : ℕ[X]) * e 3 := sorry

/-!
Ambiguities and choices.

* Vertices are `Fin n`, with `a : Fin n` the label `a.val + 1`; `h : ℕ → ℕ` is constrained
  only on `1..n` (values elsewhere are irrelevant and unused). Edge `{i,j}` with `i<j≤h(i)` is
  `adj`, symmetrized. The text's `ℕ_{>0}` colors are `ℕ+`, which also indexes the variables
  `x_1, x_2, …`.
* Coefficient ring: `ℕ[q] = Polynomial ℕ` (the text says elementary-positive over `ℕ[q]`), so
  `ℕ[q]`-membership of the coefficients is typed in. Series: `MvPowerSeries ℕ+ ℕ[X]`
  (all ring operations: `MvPowerSeries.C` embeds a polynomial as a constant series). The
  power series ring over `ℕ[X]` is a commutative semiring, so `e_λ` products and sums are OK.
  The text says that the series is `χ_G(X;q)`, "chromatic quasisymmetric function"; I do not
  assert here that it is symmetric (the text only cites Shareshian–Wachs for that).
* `χ_G`, `e_k`: defined coefficientwise as finite sums (the sum over proper colorings
  is infinite, but only finitely many contribute to each monomial); this is the same series
  and avoids `tsum`/`finsum` (junk 0 on infinite support). No `ℕ`-subtraction is used anywhere.
  `e_0 = 1`.
* `asc` and `ginv` count with `Finset.card` of a filter on the finite type `Fin n × Fin n`
  (finite), so no `Nat.card`/`ncard` junk.
* `D_G^0`: position `i`, `i+1` (`j.val = i.val + 1`), values `σ i`, `σ j`; the condition
  `σ_i > σ_{i+1} ⟹ {σ_i,σ_{i+1}} ∈ E(G)`. Values are 0-based vertices of `Fin n`.
* Partitions: `Nat.Partition n` (multiset of positive parts summing to `n`); `e_λ` is the
  multiset product. "θ_G(σ) ⊢ n" is typed by `Nat.Partition n`.
* "Deterministic terminating procedure": rendered as a Mathlib-`Computable₂`
  (partial-recursive total, i.e. computable and terminating) function `F` on the encodings
  `G.hList : List ℕ` (the list `[h(1),…,h(n)]`; `n` is its length) and `permList σ`
  (the list of values `σ_i - 1`), producing a list read as a multiset of parts of `θ_G(σ)`;
  `θ` is its decoded version on `D_G^0` and arbitrary outside `D_G^0` (the text defines it only
  on `D_G^0`). Caveat: computability alone is a weak rendering of the text's specific
  procedure. Given any valid assignment θ for each `(n, G)` there is a computable `F` by
  finite search, so the real content is the existence of the identity (main:witness); the
  text's procedure being a specific construction, its running time ("may be large"), and
  "map on individual inputs" are not captured. The "formal symmetric-function identity" is
  an identity in `MvPowerSeries ℕ+ ℕ[X]` (symmetry of both sides is not separately asserted).
* "In particular": existence of `c_λ ∈ ℕ[q]` with `χ_G = ∑_λ c_λ e_λ`. The elementary
  coefficients are unique (the `e_λ` for `λ ⊢ n` are linearly independent) so this says the
  coefficients lie in `ℕ[q]`; uniqueness itself is not stated in the text and not formalized.
  The statement is for all `n` and `G`, matching "every elementary coefficient".
  The statement is a pure existence over `ℕ[q]` and is not derived from `reading_main`
  inside this file.
* Path example: `G = pathG` has `h = (2,3,3)` (edges `1-2`, `2-3`); `e_{(2,1)} = e_2 * e_1`,
  `e_{(3)} = e_3`. The text's individual assignment of `132`, `213` and the `D_G^0` listing
  with degrees `0,1,1,2` are not formalized as separate claims (the text says the equation
  does not by itself determine them).
* The statement is not about `n = 0` specially: `NUIG 0` exists, `Nat.Partition 0` has the
  empty partition, the identity reads `χ = 1`.
-/

end ReaderB

-- ===== reader C: runs/2026-12-02T0628Z/O/chromatic/C/reading.lean

/-!
Blind reading of the elementary positivity of chromatic quasisymmetric functions of natural
unit interval graphs (family chromatic), written from the excerpt of the paper alone. Vertices
are the elements of Fin n, with the paper's vertex i corresponding to the natural number i minus
one. The claims are stated as `sorry` theorems. See the comment block at the end for every
ambiguity and choice.
-/

open Classical

namespace ReaderC

variable {n : ℕ}

/-- The sequence h is a valid input: weakly increasing and with i at most h(i) for each vertex i.
The upper bound h(i) at most n is automatic, since h maps into Fin n. -/
def ValidH (h : Fin n → Fin n) : Prop :=
  Monotone h ∧ ∀ i, i ≤ h i

/-- The edge relation of the natural unit interval graph: the unordered pair {i, j} is an edge
exactly when, for the smaller vertex a and the larger vertex b, b is at most h(a). -/
def IsEdge (h : Fin n → Fin n) (i j : Fin n) : Prop :=
  (i < j ∧ j ≤ h i) ∨ (j < i ∧ i ≤ h j)

/-- A proper colouring: a map f from the vertices to the positive integers with distinct values
on adjacent vertices. -/
def IsProper (h : Fin n → Fin n) (f : Fin n → ℕ) : Prop :=
  (∀ i, 0 < f i) ∧ ∀ i j, IsEdge h i j → f i ≠ f j

/-- The ascent count asc_G(f): the number of edges {a, b} with a < b and f a < f b. Each edge is
counted once, through its smaller endpoint a. -/
noncomputable def asc (h : Fin n → Fin n) (f : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter
    (fun p : Fin n × Fin n => p.1 < p.2 ∧ IsEdge h p.1 p.2 ∧ f p.1 < f p.2)).card

/-- The exponent vector of the monomial product of x_{f(a)} over the vertices a: the finitely
supported function from the variable indices to the naturals counting how often each colour
occurs. -/
noncomputable def expo (f : Fin n → ℕ) : ℕ →₀ ℕ :=
  ∑ a, Finsupp.single (f a) 1

/-- The chromatic quasisymmetric function chi_G(X; q) as a formal power series in the countably
many variables x_0, x_1, ... (indexed by ℕ), with coefficients in ℕ[q] = Polynomial ℕ. The
coefficient of the monomial with exponent vector d is the sum over proper colourings f with
expo f = d, each weighted by q to the power asc_G(f). Such colourings take values in the support
of d, a finite set, so the sum is finite and well defined. Colour 0 is never used, since
proper colourings take positive values. -/
noncomputable def chi (h : Fin n → Fin n) : MvPowerSeries ℕ (Polynomial ℕ) :=
  fun d =>
    ∑ f ∈ Fintype.piFinset (fun _ : Fin n => d.support),
      if IsProper h f ∧ expo f = d then Polynomial.X ^ asc h f else 0

/-- The elementary symmetric function e_k in the countably many variables: the coefficient of
the exponent vector d is 1 when d is a 0-1 vector with total degree k, and 0 otherwise. -/
noncomputable def eK (k : ℕ) : MvPowerSeries ℕ (Polynomial ℕ) :=
  fun d => if (∀ i, d i ≤ 1) ∧ d.sum (fun _ m => m) = k then 1 else 0

/-- e_lambda for a multiset of parts: the product of e over the parts. For a partition lambda
this is the product of e_{lambda_i} over its parts. -/
noncomputable def eMS (μ : Multiset ℕ) : MvPowerSeries ℕ (Polynomial ℕ) :=
  (μ.map eK).prod

/-- D_G^0: the permutations sigma of [n] such that whenever sigma_i > sigma_{i+1}, the pair
{sigma_i, sigma_{i+1}} is an edge of G. Positions are the vertices of Fin n, and sigma_i is
sigma i. -/
noncomputable def DG0 (h : Fin n → Fin n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter
    (fun σ => ∀ i j : Fin n, j.val = i.val + 1 → σ j < σ i → IsEdge h (σ i) (σ j))

/-- ginv_G(sigma): the number of position pairs i < j with sigma_i > sigma_j and the pair
{sigma_i, sigma_j} an edge of G. -/
noncomputable def ginv (h : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter
    (fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1 ∧ IsEdge h (σ p.1) (σ p.2))).card

/-- Theorem 1.1. There is a deterministic terminating procedure theta that, given n, a natural
unit interval graph on [n] (encoded by its sequence h) and a sigma in D_G^0, returns a partition
theta_G(sigma) of n, such that chi_G(X; q) equals the sum over sigma in D_G^0 of
q to the ginv_G(sigma) times e of theta_G(sigma). The procedure is one total function of all its
inputs, uniform in n and G. -/
theorem reading_chromatic_thm_1_1 :
    ∃ θ : (n : ℕ) → (Fin n → Fin n) → Equiv.Perm (Fin n) → Nat.Partition n,
      ∀ (n : ℕ) (h : Fin n → Fin n), ValidH h →
        chi h = ∑ σ ∈ DG0 h, MvPowerSeries.C (Polynomial.X ^ ginv h σ) * eMS (θ n h σ).parts :=
  sorry

/-- The "in particular": every elementary coefficient of chi_G(X; q) lies in ℕ[q]. Formalized as:
for every valid h there is an expansion chi = sum over partitions l of C(c l) times e_l, with each
coefficient c l in Polynomial ℕ. -/
theorem reading_chromatic_in_particular :
    ∀ (n : ℕ) (h : Fin n → Fin n), ValidH h →
      ∃ c : Nat.Partition n → Polynomial ℕ,
        chi h = ∑ l : Nat.Partition n, MvPowerSeries.C (c l) * eMS l.parts :=
  sorry

/-- The path example (main:path-example): for the path 1 - 2 - 3, that is h = (2, 3, 3) in the
paper's one-based notation, which is ![1, 2, 2] in the zero-based notation used here,
chi_G(X; q) equals q e_{(2,1)} + (1 + q + q^2) e_{(3)}. -/
theorem reading_chromatic_path_example :
    chi (n := 3) (![1, 2, 2] : Fin 3 → Fin 3) =
      MvPowerSeries.C Polynomial.X * eMS ({2, 1} : Multiset ℕ) +
        MvPowerSeries.C (1 + Polynomial.X + Polynomial.X ^ 2) * eMS ({3} : Multiset ℕ) :=
  sorry

end ReaderC

/-
AMBIGUITIES AND CHOICES (chromatic)

1. Vertices. The paper uses vertices 1, ..., n. I use Fin n with vertex i of the paper being the
   element i minus one of Fin n. Order, the edge relation, and the sequence h are transported
   accordingly, so the graph is the same. The condition i at most h(i) at most n becomes i at most
   h(i) in Fin n, and weak monotonicity becomes Monotone h.

2. Natural unit interval graph. The edge set is {i, j} with i < j at most h(i). I encode this as
   the symmetric relation IsEdge, so a pair is an edge when the smaller vertex a has the larger
   vertex b at most h(a). The graph is determined by h, and h is determined by the graph (h(i)
   is the largest forward neighbour of i, or i itself), so passing h to the procedure is
   passing the graph.

3. Proper colourings. A map f from vertices to positive integers with distinct values on
   adjacent vertices. Colours are naturals, and the positivity clause enforces the paper's
   f : [n] -> N_{>0}. The colour set is ℕ, and colour 0 is excluded by positivity.

4. Variables. The paper's X = (x_1, x_2, ...) is indexed by ℕ, so x_0 exists but never occurs
   in chi, since colourings are positive. Countably many variables are handled by
   MvPowerSeries ℕ: a monomial is a finitely supported exponent vector, and power series allow
   infinitely many variables as long as each monomial has finite degree. The coefficient of each
   monomial is a finite sum: the colourings with a given exponent vector d take values in the
   finite support of d (junk-free, since the sum is over piFinset of the support).

5. Coefficients. ℕ[q] is Polynomial ℕ (the q-variable is Polynomial.X). The power series
   coefficients are in ℕ[q], as the paper requires ("coefficients in ℕ[q]" in the elementary
   basis). I chose ℕ, not ℤ, for the power series coefficient ring; this is the reading in which
   the statement is about ℕ[q] directly.

6. asc. Counted over ordered pairs (a, b) with a < b and {a, b} an edge, with f a < f b, so each
   edge is counted once. This matches the paper's count over unordered edges with a < b.

7. e_k and e_lambda. e_k is the power series whose coefficient at d is 1 when d is a 0-1 vector
   of total degree k, and 0 otherwise. This is the sum over k-element subsets of the product of
   those variables. e_0 is 1. e_lambda is the product of e over the parts; partitions are given
   by Nat.Partition n, and eMS takes a multiset of parts. The "∑" with an empty multiset is 1.

8. D_G^0 and ginv. The permutation sigma is an Equiv.Perm (Fin n), with sigma_i = sigma i. The
   descent condition is sigma_i > sigma_{i+1} with i and i+1 positions; in code, j = i + 1 as
   naturals. ginv counts pairs of positions i < j with sigma_i > sigma_j and {sigma_i, sigma_j} an
   edge (IsEdge is symmetric, so the order of the two values does not matter).

9. Theorem 1.1, "deterministic terminating procedure". A Lean function is total and deterministic
   by construction, so termination and determinism are built into the existential
   ∃ theta. The procedure's running time, and whether theta is computable in the sense of
   Turing machines, are not formalized. The paper says "its running time may be large", so no
   polynomial bound is claimed or formalized. theta is a function of n, the graph (through h) and
   sigma; the text's procedure takes (G, sigma), which determines h as noted in item 2. The
   identity is required only for valid h and for the sum over sigma in D_G^0; theta's values
   outside D_G^0 are unconstrained.

10. Partition output. theta returns Nat.Partition n, a partition of n by the Mathlib structure,
    so theta_G(sigma) has positive parts summing to n. This matches "a partition theta_G(sigma)
    of n".

11. Uniformity. The theorem quantifies over all n and all valid h inside the existential over theta,
    so one procedure works for all n and G, as the text says ("uniformly in n and G").

12. "In particular". The text says every elementary coefficient of chi lies in ℕ[q]. The
    elementary coefficients of a symmetric function in the basis e_lambda are determined (the e
    are a basis of the symmetric functions in the usual sense), but I did not formalize uniqueness
    or the symmetry of chi. I formalized the consequence as the existence of an expansion
    chi = sum over partitions of C(c_l) times e_l with c_l in Polynomial ℕ. Since the coefficient
    type is already Polynomial ℕ, this is the content of the claim as stated; the substance of the
    claim lies in the theorem's expansion.

13. Path example. h = (2, 3, 3) in one-based notation is ![1, 2, 2] in zero-based notation. The
    graph is the path 0 - 1 - 2 (i.e. 1 - 2 - 3). The expansion is chi = q e_{(2,1)} + (1 + q + q^2)
    e_{(3)}, with e_lambda given by eMS on the multisets {2, 1} and {3}. The theorem's
    main:path-example is stated as an equation in the power series, not as a claim about which
    permutation goes to which partition; the procedure's individual choice is not given by this
    equation (as the paper also says).

14. Symmetry. The excerpt says the function is symmetric (proved by Shareshian and Wachs), and
    the theorem's identity lies in the symmetric functions. I did not formalize the symmetric
    function ring; the power series is in the countably many variables without a symmetry clause.

15. Junk values. ℕ subtraction does not occur. Division does not occur. The Finset sums are over
    finite types (Fin n, Equiv.Perm (Fin n), piFinset of finite supports, Nat.Partition n), so
    cardinalities are the genuine finite counts. Polynomial.X ^ asc uses natural powers only.
-/
