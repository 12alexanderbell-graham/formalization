import Mathlib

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
