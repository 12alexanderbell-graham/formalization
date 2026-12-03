import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)


/-!
# Reader A: entropy-rate dimension formula for self-similar measures on the line (O148)

An indexed family `φ_i(x) = r_i x + t_i`, `i : ι` with `ι` a finite type (repeated maps allowed),
is given by the two functions `r t : ι → ℝ`. Affine maps of the line are encoded as pairs
`(slope, translation) : ℝ × ℝ`, so equality of maps is equality of both components.
-/

open MeasureTheory Filter Topology Set Finset

open scoped ENNReal

namespace ReaderA

variable {ι : Type*} [Fintype ι]

/-- Composition of affine maps encoded as `(a, b) ↦ (x ↦ a x + b)`:
`(f ∘ g)(x) = f.1 * (g.1 * x + g.2) + f.2`. -/
def affComp (f g : ℝ × ℝ) : ℝ × ℝ := (f.1 * g.1, f.1 * g.2 + f.2)

/-- `φ_w = φ_{i_1} ∘ ⋯ ∘ φ_{i_n}` for a word `w = i_1 ⋯ i_n` (a list); the empty word gives the
identity `(1, 0)`. -/
def wordMapList (r t : ι → ℝ) : List ι → ℝ × ℝ
  | [] => (1, 0)
  | i :: w => affComp (r i, t i) (wordMapList r t w)

/-- `φ_w` for a word of length `n`, `w : Fin n → ι` (`w 0` is applied last). -/
def wordMap (r t : ι → ℝ) {n : ℕ} (w : Fin n → ι) : ℝ × ℝ := wordMapList r t (List.ofFn w)

/-- `p_w = p_{i_1} ⋯ p_{i_n}`. -/
def wordProb (p : ι → ℝ) {n : ℕ} (w : Fin n → ι) : ℝ := ∏ k, p (w k)

/-- An exact overlap: `φ_u = φ_v` (as complete affine maps) for distinct words `u ≠ v` of the same
positive length. -/
def HasExactOverlap (r t : ι → ℝ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ∃ u v : Fin n → ι, u ≠ v ∧ wordMap r t u = wordMap r t v

open Classical in
/-- `P(G_n = g) = Σ_{w ∈ Λ^n, φ_w = g} p_w`: the law of the random map `G_n`, on maps. -/
noncomputable def lawG (r t p : ι → ℝ) (n : ℕ) (g : ℝ × ℝ) : ℝ :=
  ∑ w ∈ (univ : Finset (Fin n → ι)).filter (fun w => wordMap r t w = g), wordProb p w

open Classical in
/-- Shannon entropy (base two) of `G_n`: `H(G_n) = -Σ_g P(G_n = g) log₂ P(G_n = g)`, the sum over
the finitely many maps `g` that `G_n` takes (each has positive probability when `p > 0`; in any
case Mathlib's `Real.logb 2 0 = 0`, matching `0 log 0 = 0`). -/
noncomputable def entropyG (r t p : ι → ℝ) (n : ℕ) : ℝ :=
  -∑ g ∈ (univ : Finset (Fin n → ι)).image (fun w => wordMap r t w),
      lawG r t p n g * Real.logb 2 (lawG r t p n g)

/-- `h_RW(Φ,p) = inf_{n ≥ 1} H(G_n)/n`, indexed by `n + 1` with `n : ℕ` so `n = 0` is excluded.
The family is bounded below by `0` (entropies are non-negative), so `iInf` in `ℝ` is the true
infimum. -/
noncomputable def hRW (r t p : ι → ℝ) : ℝ :=
  ⨅ n : ℕ, entropyG r t p (n + 1) / ((n + 1 : ℕ) : ℝ)

/-- `χ(Φ,p) = -Σ_i p_i log₂ |r_i|` (`|r_i| > 0`). -/
noncomputable def lyapunov (r p : ι → ℝ) : ℝ := -∑ i, p i * Real.logb 2 |r i|

/-- `H(p) = -Σ_i p_i log₂ p_i`. -/
noncomputable def entropyP (p : ι → ℝ) : ℝ := -∑ i, p i * Real.logb 2 (p i)

/-- Standing hypotheses: `0 < |r_i| < 1`, `p` strictly positive probability vector. -/
def Contracting (r : ι → ℝ) : Prop := ∀ i, 0 < |r i| ∧ |r i| < 1

def PosProbVec (p : ι → ℝ) : Prop := (∀ i, 0 < p i) ∧ ∑ i, p i = 1

/-- `μ` is a Borel probability measure with `μ = Σ_i p_i (φ_i)_* μ`. -/
def IsSelfSimilarMeasure (r t p : ι → ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ = ∑ i, ENNReal.ofReal (p i) • μ.map (fun x => r i * x + t i)

/-- Lower Hausdorff dimension of a measure: `inf {dim_H E : E Borel, ν(E) > 0}`, as an infimum in
`ℝ≥0∞` (where `dimH` lives). For a probability measure the index set contains `E = univ`. -/
noncomputable def measureDimH (ν : Measure ℝ) : ℝ≥0∞ :=
  ⨅ (E : Set ℝ) (_ : MeasurableSet E) (_ : 0 < ν E), dimH E

/-- Existence and uniqueness of the self-similar measure, so that statements quantified over all
`μ` with `IsSelfSimilarMeasure` are about the self-similar measure `μ_{Φ,p}`. -/
theorem reading_selfSimilar_existsUnique [Nonempty ι] (r t p : ι → ℝ)
    (hr : Contracting r) (hp : PosProbVec p) :
    ∃! μ : Measure ℝ, IsSelfSimilarMeasure r t p μ := sorry

/-- The limit form of `h_RW`: `H(G_n)/n → h_RW` (as `n → ∞`, `n ≥ 1`). -/
theorem reading_hRW_limit [Nonempty ι] (r t p : ι → ℝ)
    (hr : Contracting r) (hp : PosProbVec p) :
    Tendsto (fun n : ℕ => entropyG r t p (n + 1) / ((n + 1 : ℕ) : ℝ)) atTop
      (𝓝 (hRW r t p)) := sorry

/-- Theorem `thm:main`: `dim_H μ_{Φ,p} = min {1, h_RW/χ}`. `h_RW/χ ≥ 0`, so
`ENNReal.ofReal` is faithful. -/
theorem reading_main [Nonempty ι] (r t p : ι → ℝ)
    (hr : Contracting r) (hp : PosProbVec p) (μ : Measure ℝ)
    (hμ : IsSelfSimilarMeasure r t p μ) :
    measureDimH μ = min 1 (ENNReal.ofReal (hRW r t p / lyapunov r p)) := sorry

/-- Corollary `cor:no-overlaps`. -/
theorem reading_noOverlaps [Nonempty ι] (r t p : ι → ℝ)
    (hr : Contracting r) (hno : ¬ HasExactOverlap r t) (hp : PosProbVec p) (μ : Measure ℝ)
    (hμ : IsSelfSimilarMeasure r t p μ) :
    measureDimH μ = min 1 (ENNReal.ofReal (entropyP p / lyapunov r p)) := sorry

/-- Corollary `cor:homogeneous`: `m ≥ 2` maps `x ↦ λ x + t_i`, `0 < λ < 1`. -/
theorem reading_homogeneous (m : ℕ) (hm : 2 ≤ m) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (t : Fin m → ℝ) (hno : ¬ HasExactOverlap (fun _ : Fin m => lam) t)
    (p : Fin m → ℝ) (hp : PosProbVec p) (μ : Measure ℝ)
    (hμ : IsSelfSimilarMeasure (fun _ : Fin m => lam) t p μ) :
    measureDimH μ = min 1 (ENNReal.ofReal (entropyP p / Real.logb 2 (1 / lam))) := sorry

/-- The attractor `K_Φ` as the set of all coding limits
`lim_n φ_{ω_1} ∘ ⋯ ∘ φ_{ω_n}(0)` over all addresses `ω : ℕ → ι`
(`φ_w(0)` is the translation part of `φ_w`). -/
def attractor (r t : ι → ℝ) : Set ℝ :=
  {x | ∃ ω : ℕ → ι, Tendsto (fun n : ℕ => (wordMap r t (fun k : Fin n => ω k)).2) atTop (𝓝 x)}

/-- `s` solves the similarity-dimension equation: `s ≥ 0` and `Σ_i |r_i|^s = 1`
(real powers of the positive bases `|r_i|`). -/
def IsSimilarityDim (r : ι → ℝ) (s : ℝ) : Prop := 0 ≤ s ∧ ∑ i, |r i| ^ s = 1

/-- The similarity dimension `s_*` exists and is unique. -/
theorem reading_similarityDim_existsUnique [Nonempty ι] (r : ι → ℝ) (hr : Contracting r) :
    ∃! s : ℝ, IsSimilarityDim r s := sorry

/-- Corollary `cor:set`: without exact overlaps, `dim_H K_Φ = min {1, s_*}`. -/
theorem reading_set [Nonempty ι] (r t : ι → ℝ) (hr : Contracting r)
    (hno : ¬ HasExactOverlap r t) (s : ℝ) (hs : IsSimilarityDim r s) :
    dimH (attractor r t) = min 1 (ENNReal.ofReal s) := sorry

end ReaderA

/-
Ambiguities and choices (reader A).

* Family: indexed by a `Fintype ι` (`Nonempty ι` assumed in the theorems; a positive probability
  vector forces it anyway), maps `x ↦ r i * x + t i`, `0 < |r i| < 1` (`Contracting`), `t i` any
  real; repeated maps, negative and unequal ratios allowed. Affine maps are pairs
  `(slope, translation)`; `wordMap` composes with `w 0` outermost, matching
  `φ_w = φ_{i_1} ∘ ⋯ ∘ φ_{i_n}`.
* Self-similar measure: not constructed. `IsSelfSimilarMeasure` is "Borel probability measure
  with `μ = Σ p_i (φ_i)_* μ`" (weights cast by `ENNReal.ofReal`, faithful as `p i > 0`;
  `Measure.map` of a continuous map). Existence and uniqueness is the separate theorem
  `reading_selfSimilar_existsUnique`, so the main statements (for every such `μ`) are about the
  unique `μ_{Φ,p}` and are not vacuous.
* Exact overlap: equality of `(slope, translation)` pairs for distinct words of the same length
  `n ≥ 1`. Lemma `lem:overlap-lengths` not stated.
* `P(G_n = g)`: sum of `p_w` over words of length `n` with `φ_w = g` (law on maps, not words).
  `H(G_n)` sums over the image of `w ↦ φ_w` only; all those `g` have positive probability, and in
  any case `Real.logb 2 0 = 0` gives `0 log 0 = 0`. Logarithms base two via `Real.logb 2`.
* `h_RW`: defined as the infimum `⨅ n : ℕ, H(G_{n+1})/(n+1)` (so `n ≥ 1`, no `H(G_0)/0`); the
  family is bounded below by `0`, so the real `iInf` is not junk. The limit form is the separate
  theorem `reading_hRW_limit`.
* `χ = -Σ p_i log₂ |r_i|` (positive under the hypotheses), `H(p) = -Σ p_i log₂ p_i`.
* Lower Hausdorff dimension of `ν`: `⨅` over measurable `E ⊆ ℝ` with `0 < ν E` of Mathlib's
  `dimH E : ℝ≥0∞`, taken in `ℝ≥0∞` (complete lattice). The index set is nonempty for a probability
  measure (`E = univ`, `ν univ = 1`).
* `min{1, ·}` in `ℝ≥0∞`: `min 1 (ENNReal.ofReal (h / χ))`. Since `h ≥ 0` and `χ > 0`, `h/χ ≥ 0`
  and `ofReal` loses nothing (same for `H(p)/χ`, `H(p)/log₂(1/λ)`, `s_* ≥ 0`).
* `cor:homogeneous`: `ι = Fin m`, `m ≥ 2`, all `r_i = λ ∈ (0,1)`, `log(1/λ)` as
  `Real.logb 2 (1 / λ) > 0`.
* Attractor `K_Φ`: the set of all coding limits `lim_n φ_{ω_1}∘⋯∘φ_{ω_n}(0)` (address
  `ω : ℕ → ι`, with `ω 0` playing `I_1`), no choice function. The characterisation as the unique
  nonempty compact `K = ⋃ φ_i(K)` is not used.
* `s_*`: the predicate `IsSimilarityDim r s` (`s ≥ 0`, `Σ |r_i|^s = 1`, `Real.rpow` of positive
  bases), with existence and uniqueness stated separately; `cor:set` is stated for every `s`
  satisfying it. For one symbol the unique solution is `0` (as `|r| < 1`).
-/

end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)


open MeasureTheory Filter Topology Set MeasureTheory.Measure
open scoped ENNReal

namespace ReaderB

noncomputable section

/-- A finite nonempty indexed family `x ↦ r i * x + t i` with `0 < |r i| < 1`
(repeated maps allowed; indexed by a `Fintype`). -/
structure Sys (ι : Type) [Fintype ι] where
  r : ι → ℝ
  t : ι → ℝ
  r_ne : ∀ i, 0 < |r i|
  r_lt : ∀ i, |r i| < 1

/-- A strictly positive probability vector. -/
structure ProbVec (ι : Type) [Fintype ι] where
  p : ι → ℝ
  pos : ∀ i, 0 < p i
  sum_one : ∑ i, p i = 1

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- The affine map `φ_i` as a function. -/
def Sys.map (S : Sys ι) (i : ι) (x : ℝ) : ℝ := S.r i * x + S.t i

/-- Complete affine map `φ_w`, as the pair (slope, translation), for a word `w` of length `n`:
`φ_w = φ_{w 0} ∘ ⋯ ∘ φ_{w (n-1)}`; the empty word gives `(1,0)`. -/
def Sys.wordMap (S : Sys ι) {n : ℕ} (w : Fin n → ι) : ℝ × ℝ :=
  (List.ofFn w).foldr (fun i g => (S.r i * g.1, S.r i * g.2 + S.t i)) (1, 0)

/-- `p_w = p_{w 0} ⋯ p_{w (n-1)}`. -/
def ProbVec.wordProb (P : ProbVec ι) {n : ℕ} (w : Fin n → ι) : ℝ := ∏ k, P.p (w k)

/-- Exact overlap: two distinct words of the same positive length with equal complete affine maps
(slope and translation). -/
def Sys.HasExactOverlap (S : Sys ι) : Prop :=
  ∃ (n : ℕ) (u v : Fin n → ι), 0 < n ∧ u ≠ v ∧ S.wordMap u = S.wordMap v

def Sys.NoExactOverlaps (S : Sys ι) : Prop := ¬ S.HasExactOverlap

open Classical in
/-- `P(G_n = g) = Σ_{w : φ_w = g} p_w`: the law of the random map, not of the word. -/
def lawG (S : Sys ι) (P : ProbVec ι) (n : ℕ) (g : ℝ × ℝ) : ℝ :=
  ∑ w ∈ (Finset.univ : Finset (Fin n → ι)).filter (fun w => S.wordMap w = g), P.wordProb w

open Classical in
/-- Shannon entropy (base two) of `G_n`: sum over the finite support (the image of
`wordMap`, on which the law is positive), `-q log₂ q` via `Real.negMulLog q / log 2`.
So `0 log 0` never occurs. -/
def entropyG (S : Sys ι) (P : ProbVec ι) (n : ℕ) : ℝ :=
  ∑ g ∈ (Finset.univ : Finset (Fin n → ι)).image S.wordMap,
    Real.negMulLog (lawG S P n g) / Real.log 2

/-- `h_RW` defined as the infimum over `n ≥ 1` of `H(G_n)/n` (index `n+1`, so no division
by zero and no `n = 0`); the set is bounded below by 0 so `iInf` is the true infimum. -/
def hRW (S : Sys ι) (P : ProbVec ι) : ℝ :=
  ⨅ n : ℕ, entropyG S P (n + 1) / ((n + 1 : ℕ) : ℝ)

/-- The printed other form: the limit equals the infimum. -/
theorem readingHRW_limit (S : Sys ι) (P : ProbVec ι) :
    Tendsto (fun n : ℕ => entropyG S P (n + 1) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (hRW S P)) := sorry

/-- Lyapunov exponent `χ = -Σ p_i log₂ |r_i|`. -/
def chi (S : Sys ι) (P : ProbVec ι) : ℝ := -∑ i, P.p i * Real.logb 2 |S.r i|

/-- `H(p) = -Σ p_i log₂ p_i`. -/
def Hp (P : ProbVec ι) : ℝ := ∑ i, Real.negMulLog (P.p i) / Real.log 2

/-- Lower Hausdorff dimension of a measure: infimum in `ℝ≥0∞` of `dimH E` over Borel `E`
with `ν E > 0` (nonempty for a probability measure: `E = univ`; `ℝ≥0∞` is a complete lattice so
the `iInf` is the true infimum). -/
def lowerDimH (ν : Measure ℝ) : ℝ≥0∞ :=
  ⨅ (E : Set ℝ) (_ : MeasurableSet E ∧ 0 < ν E), dimH E

/-- `μ` is a self-similar measure: a Borel probability measure with `μ = Σ p_i (φ_i)_* μ`. -/
def IsSelfSimilar (S : Sys ι) (P : ProbVec ι) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
    μ = ∑ i, ENNReal.ofReal (P.p i) • μ.map (S.map i)

/-- Existence and uniqueness of the self-similar measure (so the statements below are not
vacuous). -/
theorem readingExistsUniqueMeasure (S : Sys ι) (P : ProbVec ι) :
    ∃! μ : Measure ℝ, IsSelfSimilar S P μ := sorry

/-- Theorem thm:main. `min {1, h/χ}` is computed in `ℝ` (χ > 0 follows from `|r_i| < 1`
and `Σ p_i = 1`; `h ≥ 0`) and cast to `ℝ≥0∞` with `ENNReal.ofReal` (argument nonnegative). -/
theorem readingMain (S : Sys ι) (P : ProbVec ι) (μ : Measure ℝ) (hμ : IsSelfSimilar S P μ) :
    lowerDimH μ = ENNReal.ofReal (min 1 (hRW S P / chi S P)) := sorry

/-- Corollary cor:no-overlaps. -/
theorem readingNoOverlaps (S : Sys ι) (hS : S.NoExactOverlaps) (P : ProbVec ι) (μ : Measure ℝ)
    (hμ : IsSelfSimilar S P μ) :
    lowerDimH μ = ENNReal.ofReal (min 1 (Hp P / chi S P)) := sorry

/-- Corollary cor:homogeneous: `m ≥ 2` maps with common ratio `λ ∈ (0,1)`. `log(1/λ)` is
`Real.logb 2 (1/λ)`. -/
theorem readingHomogeneous (m : ℕ) [NeZero m] (hm : 2 ≤ m) (lam : ℝ) (h0 : 0 < lam)
    (h1 : lam < 1) (t : Fin m → ℝ) (P : ProbVec (Fin m)) (μ : Measure ℝ)
    (hnov : (Sys.mk (ι := Fin m) (fun _ => lam) t (fun _ => by rw [abs_of_pos h0]; exact h0)
      (fun _ => by rw [abs_of_pos h0]; exact h1)).NoExactOverlaps)
    (hμ : IsSelfSimilar (Sys.mk (ι := Fin m) (fun _ => lam) t
      (fun _ => by rw [abs_of_pos h0]; exact h0)
      (fun _ => by rw [abs_of_pos h0]; exact h1)) P μ) :
    lowerDimH μ = ENNReal.ofReal (min 1 (Hp P / Real.logb 2 (1 / lam))) := sorry

/-- The attractor: the unique nonempty compact `K` with `K = ⋃ φ_i(K)` (I define it through the
equation; existence and uniqueness are the next theorem). -/
def IsAttractor (S : Sys ι) (K : Set ℝ) : Prop :=
  IsCompact K ∧ K.Nonempty ∧ K = ⋃ i, S.map i '' K

theorem readingExistsUniqueAttractor (S : Sys ι) : ∃! K : Set ℝ, IsAttractor S K := sorry

/-- Similarity dimension: `s ≥ 0` with `Σ |r_i|^s = 1` (rpow at positive bases). -/
def IsSimDim (S : Sys ι) (s : ℝ) : Prop := 0 ≤ s ∧ ∑ i, |S.r i| ^ s = 1

/-- Existence and uniqueness of `s_*` (unique solution is 0 when there is one symbol). -/
theorem readingExistsUniqueSimDim (S : Sys ι) : ∃! s : ℝ, IsSimDim S s := sorry

/-- Corollary cor:set. -/
theorem readingSet (S : Sys ι) (hS : S.NoExactOverlaps) (K : Set ℝ) (hK : IsAttractor S K)
    (s : ℝ) (hs : IsSimDim S s) : dimH K = ENNReal.ofReal (min 1 s) := sorry

end

/-
Ambiguities and choices.
* Family: `Sys ι` with `ι` a `Fintype` and `[Nonempty ι]`, ratios real, 0<|r i|<1; maps
  `Sys.map i x = r i * x + t i`. Probability vector `ProbVec` with `p i > 0`, sum 1.
* Words are `Fin n → ι`; `φ_w = φ_{w0}∘…∘φ_{w(n-1)}`; compared as (slope, translation) pairs so
  equality is of complete affine maps. Composition: `φ_i ∘ (s,u) = (r_i s, r_i u + t_i)`.
* Exact overlap: distinct words of the same positive length (the other-length convention is
  Lemma lem:overlap-lengths, not stated).
* Law of `G_n` is on maps (pairs), `lawG`. Entropy sums over the image of `wordMap`, the finite
  support, with `Real.negMulLog` (which treats 0 log 0 = 0 anyway); base two by dividing by
  `Real.log 2`; χ uses `Real.logb 2` of `|r_i| > 0`.
* h_RW: defined as the infimum form over `n ≥ 1` (indexing `n+1`), real `iInf` over ℕ of a
  nonnegative family (bounded below); the limit form is stated as `readingHRW_limit`.
* μ: any measure satisfying the identity (`IsSelfSimilar`), with a separate theorem of existence
  and uniqueness. The main statements quantify over all such μ.
* Lower Hausdorff dimension in `ℝ≥0∞`, `iInf` over Borel `E` with `μ E > 0` (nonempty because
  μ univ = 1). The right side `min 1 (h/χ)` is computed in ℝ and cast with `ofReal`; no junk
  because χ>0 (proved from the hypotheses, not assumed) and h ≥ 0.
* Corollary homogeneous: `m ≥ 2`, `[NeZero m]` supplies `Nonempty (Fin m)`; the Sys is built
  with its proofs inline. `log(1/λ)` is `Real.logb 2 (1/lam)`.
* Attractor: through the characterizing equation (compact, nonempty, `K = ⋃ φ_i(K)`), with a
  separate existence/uniqueness theorem; no `Classical.choose`. `dimH` of a set is the
  Mathlib `ℝ≥0∞`-valued one; `min 1 s` via `ofReal` (s ≥ 0).
* Similarity dimension through the equation `Σ |r_i|^s = 1`, `s ≥ 0`; with one symbol the unique
  solution is 0, since |r|<1 makes |r|^s = 1 iff s = 0. So the existence/uniqueness theorem holds
  uniformly; the corollary is stated for any s satisfying it (such s exists uniquely).
-/

end ReaderB

end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)


/-!
# Reader C, family `selfsimilar` (target O148)

Finite indexed families of real similarities, their self-similar measures,
exact overlaps, the entropy rate of the random walk on maps, the lower Hausdorff
dimension of a measure, the attractor, and the similarity dimension, as read
from the excerpt of `selfsimilar.tex`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal Classical

namespace ReaderC.SelfSimilar

variable {ι : Type} [Fintype ι]

/-- A complete affine map x ↦ a x + b, stored as the pair (a, b). -/
abbrev Aff : Type := ℝ × ℝ

/-- The affine map of a word given as a list, φ_{i_1} ∘ ⋯ ∘ φ_{i_n}, with
φ_i(x) = r_i x + t_i. The empty word gives the identity (1, 0). Composition on the
left by φ_i sends (a, b) to (r_i a, r_i b + t_i). -/
def affWord (r t : ι → ℝ) : List ι → Aff
  | [] => (1, 0)
  | i :: w => (r i * (affWord r t w).1, r i * (affWord r t w).2 + t i)

/-- φ_w for a word w of length n, given as a function Fin n → ι. -/
def wordMap (r t : ι → ℝ) {n : ℕ} (w : Fin n → ι) : Aff :=
  affWord r t (List.ofFn w)

/-- p_w = p_{i_1} ⋯ p_{i_n}. -/
def pWord (p : ι → ℝ) {n : ℕ} (w : Fin n → ι) : ℝ :=
  ∏ k, p (w k)

/-- Every ratio satisfies 0 < |r_i| < 1. -/
def IsContr (r : ι → ℝ) : Prop :=
  ∀ i, 0 < |r i| ∧ |r i| < 1

/-- A strictly positive probability vector. -/
def IsProbVec (p : ι → ℝ) : Prop :=
  (∀ i, 0 < p i) ∧ ∑ i, p i = 1

/-- An exact overlap: distinct words of the same positive length with equal
complete affine maps (slope and translation). -/
def HasExactOverlap (r t : ι → ℝ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ u v : Fin n → ι, u ≠ v ∧ wordMap r t u = wordMap r t v

/-- No exact overlaps. -/
def NoExactOverlaps (r t : ι → ℝ) : Prop :=
  ¬ HasExactOverlap r t

/-- P(G_n = g) = Σ_{w ∈ ι^n : φ_w = g} p_w, the law of the random map G_n. -/
noncomputable def lawG (r t p : ι → ℝ) (n : ℕ) (g : Aff) : ℝ :=
  ∑ w : Fin n → ι, if wordMap r t w = g then pWord p w else 0

/-- The Shannon term -q log_2 q with 0 log 0 = 0. Applied only to probabilities,
which are nonnegative. -/
noncomputable def shannonTerm (q : ℝ) : ℝ :=
  if q = 0 then 0 else -q * Real.logb 2 q

/-- Shannon entropy in base two of the distribution P on the finite set S. -/
noncomputable def entropy2 {α : Type} (S : Finset α) (P : α → ℝ) : ℝ :=
  ∑ a ∈ S, shannonTerm (P a)

/-- H(G_n): entropy of the law of the random map G_n, summed over the finite set of
values {φ_w : w ∈ ι^n} (the image, so each map is counted once). -/
noncomputable def HG (r t p : ι → ℝ) (n : ℕ) : ℝ :=
  entropy2 (Finset.univ.image (fun w : Fin n → ι => wordMap r t w)) (lawG r t p n)

/-- H(p) = -Σ p_i log_2 p_i. -/
noncomputable def Hp (p : ι → ℝ) : ℝ :=
  entropy2 (Finset.univ : Finset ι) p

/-- The Lyapunov exponent χ = -Σ p_i log_2 |r_i| in base two. -/
noncomputable def chi (r : ι → ℝ) (p : ι → ℝ) : ℝ :=
  -∑ i, p i * Real.logb 2 |r i|

/-- h_RW as a limit: H(G_n)/n → h. -/
def IsRWRateLim (r t p : ι → ℝ) (h : ℝ) : Prop :=
  Tendsto (fun n : ℕ => HG r t p n / (n : ℝ)) atTop (𝓝 h)

/-- h_RW as an infimum over n ≥ 1: h is the greatest lower bound of H(G_n)/n, n ≥ 1
(indexed as n + 1 so that n = 0 is never used). -/
def IsRWRateInf (r t p : ι → ℝ) (h : ℝ) : Prop :=
  IsGLB (Set.range fun n : ℕ => HG r t p (n + 1) / ((n : ℝ) + 1)) h

/-- μ is a self-similar measure: a Borel probability measure with
μ = Σ_i p_i (φ_i)_* μ. -/
def IsSelfSimilar (r t p : ι → ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
    μ = ∑ i, ENNReal.ofReal (p i) • μ.map (fun x : ℝ => r i * x + t i)

/-- The lower Hausdorff dimension of a measure: the infimum over Borel sets E ⊆ ℝ
with ν(E) > 0 of dim_H E, valued in ℝ≥0∞ (infimum in a complete lattice). The set
over which the infimum is taken is nonempty since E = univ has positive mass for a
probability measure. -/
noncomputable def dimHMeas (ν : Measure ℝ) : ℝ≥0∞ :=
  ⨅ (E : Set ℝ) (_ : MeasurableSet E ∧ 0 < ν E), dimH E

/-- The similarity dimension s_*: the number s ≥ 0 with Σ |r_i|^s = 1. -/
def IsSimDim (r : ι → ℝ) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∑ i, |r i| ^ s = 1

/-- The attractor K_Φ: the set of all coding limits lim_n φ_{ω_1 ⋯ ω_n}(0) over
infinite address sequences ω : ℕ → ι for which the limit exists. -/
def attractor (r t : ι → ℝ) : Set ℝ :=
  {x | ∃ ω : ℕ → ι,
    Tendsto (fun n : ℕ => (wordMap r t (fun k : Fin n => ω k)).2) atTop (𝓝 x)}

/-! ## Existence and basic facts -/

/-- The self-similar measure exists and is unique. -/
theorem self_similar_exists_unique (r t p : ι → ℝ) (hr : IsContr r) (hp : IsProbVec p) :
    ∃! μ : Measure ℝ, IsSelfSimilar r t p μ := by
  sorry

/-- χ > 0 (so the ratio h/χ is defined). -/
theorem chi_pos (r p : ι → ℝ) (hr : IsContr r) (hp : IsProbVec p) : 0 < chi r p := by
  sorry

/-- The entropy rate exists (as a limit and as an infimum). -/
theorem rw_rate_exists (r t p : ι → ℝ) (hr : IsContr r) (hp : IsProbVec p) :
    ∃ h : ℝ, IsRWRateLim r t p h ∧ IsRWRateInf r t p h := by
  sorry

/-- The limit form and the infimum form of h_RW agree. -/
theorem rw_rate_lim_iff_inf (r t p : ι → ℝ) (hr : IsContr r) (hp : IsProbVec p) (h : ℝ) :
    IsRWRateLim r t p h ↔ IsRWRateInf r t p h := by
  sorry

/-- The similarity dimension exists and is unique. -/
theorem simDim_exists_unique [Nonempty ι] (r : ι → ℝ) (hr : IsContr r) :
    ∃! s : ℝ, IsSimDim r s := by
  sorry

/-! ## Theorem thm:main and corollaries -/

/-- Theorem thm:main: for every finite nonempty indexed family with 0 < |r_i| < 1
and every strictly positive probability vector p, the self-similar measure has
dimension min{1, h_RW / χ}. Exact overlaps are allowed. -/
theorem thm_main [Nonempty ι] (r t p : ι → ℝ) (hr : IsContr r) (hp : IsProbVec p)
    (μ : Measure ℝ) (hμ : IsSelfSimilar r t p μ) (h : ℝ) (hh : IsRWRateLim r t p h) :
    dimHMeas μ = ENNReal.ofReal (min 1 (h / chi r p)) := by
  sorry

/-- Corollary cor:no-overlaps: without exact overlaps, dim μ = min{1, H(p)/χ}. -/
theorem cor_no_overlaps [Nonempty ι] (r t p : ι → ℝ) (hr : IsContr r) (hp : IsProbVec p)
    (hno : NoExactOverlaps r t) (μ : Measure ℝ) (hμ : IsSelfSimilar r t p μ) :
    dimHMeas μ = ENNReal.ofReal (min 1 (Hp p / chi r p)) := by
  sorry

/-- Corollary cor:set: without exact overlaps, dim_H K_Φ = min{1, s_*}. -/
theorem cor_set [Nonempty ι] (r t : ι → ℝ) (hr : IsContr r) (hno : NoExactOverlaps r t)
    (s : ℝ) (hs : IsSimDim r s) :
    dimH (attractor r t) = ENNReal.ofReal (min 1 s) := by
  sorry

/-- Corollary cor:homogeneous: m ≥ 2 maps x ↦ λ x + t_i with common ratio
λ ∈ (0, 1), no exact overlaps, then dim μ = min{1, H(p)/log_2(1/λ)}. -/
theorem cor_homogeneous (m : ℕ) (hm : 2 ≤ m) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (t : Fin m → ℝ) (hno : NoExactOverlaps (fun _ : Fin m => lam) t)
    (p : Fin m → ℝ) (hp : IsProbVec p) (μ : Measure ℝ)
    (hμ : IsSelfSimilar (fun _ : Fin m => lam) t p μ) :
    dimHMeas μ = ENNReal.ofReal (min 1 (Hp p / Real.logb 2 (1 / lam))) := by
  sorry

end ReaderC.SelfSimilar

/-
Ambiguities and choices (selfsimilar family, reader C).

* Indexing. ι is a Fintype (with Nonempty stated as a hypothesis where the
  printed statement is about nonempty families). Repeated maps are allowed because
  the family is indexed by ι, not by a set of maps.
* Maps. φ_i(x) = r_i x + t_i is stored by (r, t) : ι → ℝ. Complete affine maps are
  pairs (slope, translation) in ℝ × ℝ; equality of maps is equality of these pairs.
* Words. Words of length n are functions Fin n → ι, and φ_w = φ_{w_0} ∘ ⋯ ∘ φ_{w_{n-1}}
  is computed by the recursion on List.ofFn (affWord), with the empty word the identity.
  Exact overlaps: distinct words u ≠ v of the same length n with 0 < n and equal
  complete affine maps.
* Law of G_n. P(G_n = g) sums p_w over words with φ_w = g. The entropy H(G_n) is
  computed on the finite set of distinct values (the image), so each map is one term.
* Entropy. Base two. shannonTerm q = -q log_2 q for q ≠ 0 and 0 for q = 0. The
  probabilities are nonnegative by construction (p_i > 0 for the positive case).
* h_RW. Two forms. IsRWRateLim: H(G_n)/n → h as n → ∞ (n natural, cast to ℝ, n ≥ 1
  eventually). IsRWRateInf: h is the greatest lower bound of {H(G_{n+1})/(n+1) : n ∈ ℕ},
  so the index set is n ≥ 1 and avoids H(G_0)/0. Both are predicates, not sInf/iInf,
  so no junk value arises when a set is unbounded. rw_rate_lim_iff_inf states the two
  forms agree; rw_rate_exists asserts that a value h exists. thm_main quantifies over
  h with IsRWRateLim, which is the printed limit form.
* χ. chi r p = -Σ p_i log_2 |r_i| (base two, the same base as H). Positive by
  chi_pos. The ratio h/χ is therefore never a division by zero.
* min{1, ·} in one type. h/χ is a real number, min 1 (h/χ) is real, and the dimension
  is taken in ℝ≥0∞ through ENNReal.ofReal. This is exact because h ≥ 0 and χ > 0, so
  min 1 (h/χ) ≥ 0; the nonnegativity is part of the paper's claim, not assumed here.
* Lower Hausdorff dimension. dimHMeas ν = ⨅ over Borel E ⊆ ℝ (MeasurableSet E in the
  Borel σ-algebra of ℝ) with ν E > 0, of dimH E in ℝ≥0∞. The index set is nonempty
  (E = univ), so the infimum is not an empty infimum (⊤). The printed dim_H of a measure
  is this quantity.
* Self-similar measure. A Measure ℝ that is a probability measure (Borel by default) and
  satisfies μ = Σ_i ofReal(p_i) • μ.map φ_i. self_similar_exists_unique asserts that
  exactly one such measure exists, so thm_main is not vacuous. The map φ_i is affine
  and hence measurable, so Measure.map is the genuine push-forward.
* Attractor. K_Φ is the set of all coding limits: x ∈ K iff some infinite address ω
  has lim_n φ_{ω_0 ⋯ ω_{n-1}}(0) = x (the translation part of the composed map, which is
  φ_w(0)). No Classical.choose is used.
* Similarity dimension. IsSimDim r s: 0 ≤ s and Σ |r_i|^s = 1, with Real.rpow on the
  positive base |r_i|. simDim_exists_unique asserts existence and uniqueness,
  including the one-symbol case where the unique solution is 0.
* Corollary cor_set. dimH on the attractor in ℝ≥0∞, with the same min{1, s} cast.
* Corollary cor_homogeneous. Index set Fin m with m ≥ 2. The ratio is the constant λ,
  and log(1/λ) in base two is Real.logb 2 (1 / lam). The paper's identity χ = log(1/λ)
  is not stated here; it is what the corollary's proof uses.
* Lemma lem:overlap-lengths is not stated, as the brief allows.
-/

end WrapC
