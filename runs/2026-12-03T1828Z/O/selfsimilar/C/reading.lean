import Mathlib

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
