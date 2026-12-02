import Mathlib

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
