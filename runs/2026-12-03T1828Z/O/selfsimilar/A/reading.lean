import Mathlib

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
