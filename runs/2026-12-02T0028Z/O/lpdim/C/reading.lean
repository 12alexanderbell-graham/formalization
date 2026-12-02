import Mathlib

/-!
Blind reading of O70, "Subpolynomial dimension reduction in L_p" (lpdim).
Definitions and Theorem 1.1 are written from the excerpt only.
Ambiguities and choices are recorded in the comment block at the end of this file.
-/

open MeasureTheory Filter

namespace ReaderC

noncomputable section

/-- L_p(μ)-norm of a real function f on a measure space: (∫ |f|^p dμ)^(1/p). -/
def lpNorm (p : ℝ) {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) : ℝ :=
  (∫ a, |f a| ^ p ∂μ) ^ (1 / p)

/-- Distance between two representatives of points of L_p(μ). -/
def lpDist (p : ℝ) {α : Type} [MeasurableSpace α] (μ : Measure α) (f g : α → ℝ) : ℝ :=
  lpNorm p μ (fun a => f a - g a)

/-- The ℓ_p^d norm of y : Fin d → ℝ. -/
def lpFinNorm (p : ℝ) {d : ℕ} (y : Fin d → ℝ) : ℝ :=
  (∑ k, |y k| ^ p) ^ (1 / p)

/-- The ℓ_p^d distance between two points of ℓ_p^d. -/
def lpFinDist (p : ℝ) {d : ℕ} (y z : Fin d → ℝ) : ℝ :=
  lpFinNorm p (fun k => y k - z k)

/-- The property "every n-point subset of every L_p space embeds into ℓ_p^d with
distortion D", in the sense of the displayed condition with a scale s > 0. -/
def HasEmbeddingDim (p D : ℝ) (n d : ℕ) : Prop :=
  ∀ (α : Type) [MeasurableSpace α] (μ : Measure α) (x : Fin n → α → ℝ),
    (∀ i, MemLp (x i) (ENNReal.ofReal p) μ) →
    (∀ i j, i ≠ j → 0 < lpDist p μ (x i) (x j)) →
    ∃ s : ℝ, 0 < s ∧ ∃ y : Fin n → Fin d → ℝ, ∀ i j,
      s * lpDist p μ (x i) (x j) ≤ lpFinDist p (y i) (y j) ∧
      lpFinDist p (y i) (y j) ≤ D * s * lpDist p μ (x i) (x j)

/-- d is the least integer with the property (the text's d_p(n, D)). -/
def IsDp (p D : ℝ) (n d : ℕ) : Prop :=
  HasEmbeddingDim p D n d ∧ ∀ d' : ℕ, HasEmbeddingDim p D n d' → d ≤ d'

/-- The exponent gamma(p) of Theorem 1.1 (the text's two cases, 2 - p and 1 - 2/p). -/
def gammaExp (p : ℝ) : ℝ :=
  if p < 2 then 2 - p else 1 - 2 / p

/-- Existence of the least integer d = d_p(n, D) (needed so that the bounds below are
not statements about a junk value). -/
theorem reading_lpdim_exists (p D : ℝ) (hp : 1 < p) (hD : 1 ≤ D) (n : ℕ) (hn : 2 ≤ n) :
    ∃ d : ℕ, IsDp p D n d := sorry

/-- Theorem 1.1, first display: for D > 1 and every n ≥ 2, the least d satisfies
log n / log(1 + 2D) ≤ d ≤ exp(C_{p,D} (log n)^gamma(p)), with one constant C for each (p, D). -/
theorem reading_lpdim_thm1_bounds (p D : ℝ) (hp : 1 < p) (hp2 : p ≠ 2) (hD : 1 < D) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ d : ℕ, IsDp p D n d →
      Real.log (n : ℝ) / Real.log (1 + 2 * D) ≤ (d : ℝ) ∧
      (d : ℝ) ≤ Real.exp (C * (Real.log (n : ℝ)) ^ gammaExp p) := sorry

/-- Theorem 1.1, second display: exact embeddings (D = 1) for n ≥ 9:
floor((n-1)/4)^2 ≤ d_p(n, 1) ≤ binomial(n, 2). -/
theorem reading_lpdim_exact (p : ℝ) (hp : 1 < p) (hp2 : p ≠ 2) (n : ℕ) (hn : 9 ≤ n)
    (d : ℕ) (hd : IsDp p 1 n d) :
    ((n - 1) / 4) ^ 2 ≤ d ∧ d ≤ Nat.choose n 2 := sorry

/-- Theorem 1.1, third display (the stated consequence): for any choice dfun n = d_p(n, D)
for n ≥ 2, log d_p(n, D) / log n tends to 0 if D > 1 and to 2 if D = 1. -/
theorem reading_lpdim_limit (p : ℝ) (hp : 1 < p) (hp2 : p ≠ 2) (D : ℝ) (hD : 1 ≤ D)
    (dfun : ℕ → ℕ) (hdfun : ∀ n : ℕ, 2 ≤ n → IsDp p D n (dfun n)) :
    Tendsto (fun n : ℕ => Real.log ((dfun n : ℕ) : ℝ) / Real.log (n : ℝ)) atTop
      (nhds (if 1 < D then 0 else 2)) := sorry

end

end ReaderC

/-
AMBIGUITIES AND CHOICES (reader C, O70)

1. "Any L_p space". Taken as: all measure spaces (α : Type, any measurable space,
   any measure μ, no sigma-finiteness assumed), and points given as functions
   x i : α → ℝ with MemLp (x i) (ENNReal.ofReal p) μ. An element of L_p(μ) is a class
   of such functions modulo a.e. equality; distances are invariant under this, so
   quantifying over representatives is the same as quantifying over points. Any real
   L_p space is isometric to some L_p(μ), and isometries preserve the required
   inequalities, so this quantifies over all real L_p spaces up to isometry. Universe
   is Type (α in universe 0); I did not check that a larger universe gives the same
   quantity.

2. "n-point subset": the points x i are required to be pairwise distinct in the
   L_p metric (0 < lpDist for i ≠ j), not merely distinct as functions. This is the
   metric meaning of an n-point set.

3. The distortion inequality: "there are y_i in ℓ_p^d and s > 0" is read with the
   scale s chosen after the subset is given and before/with the y_i. Quantifier
   order follows the text: for each subset, exists (s, y). The bounds are with
   s ‖x_i - x_j‖ ≤ ‖y_i - y_j‖ ≤ D s ‖x_i - x_j‖ for all i, j (including i = j,
   where both sides are 0).

4. Least integer. d_p(n, D) is the least d with the property. I did not use sInf
   (junk on empty set). IsDp n d says: d has the property and d is below every d' with
   the property. The bounds are stated for every d with IsDp, and existence is a
   separate theorem (reading_lpdim_exists), so the bounds are not vacuous junk.
   Existence is claimed by the text implicitly (the bounds presuppose d_p is defined).

5. Theorem 1.1 fixes 1 < p < infinity with p ≠ 2; the p ≠ 2 hypothesis is included.
   The constant C depends on p and D only; it is quantified existentially before n.
   For the upper bound, the text says "C_{p,D} < infinity" which is a real number.
   For p = 2 the text gives a separate bound, not formalized here.

6. gammaExp p := if p < 2 then 2 - p else 1 - 2/p. For p ≠ 2 this equals the text's
   two cases exactly (1 < p < 2 and 2 < p < infinity).

7. Exponent convention: (log n)^gamma uses Real.rpow; log n ≥ log 2 > 0 for n ≥ 2, so
   no negative-base issue. log(1 + 2D) > 0 since D > 1. The lower bound divides by
   log(1 + 2D), which is positive since D > 1 (the lower-bound display uses D > 1).

8. Exact bounds: floor((n-1)/4) is ℕ division, (n - 1) is ℕ subtraction but n ≥ 9 so
   it is genuine. d_p(n,1) ≤ binom(n,2) is read as: the least d is at most
   Nat.choose n 2. The lower bound is for the least d, as in the text.

9. Limit: stated for an arbitrary sequence dfun : ℕ → ℕ with dfun n = d_p(n, D) for
   n ≥ 2 (IsDp determines d_p(n, D) uniquely when it exists, so this is no loss). The
   limit is over n → infinity along ℕ. Real.log of dfun n is only used where dfun n ≥ 1
   (this follows from the lower bound for D > 1 and from the exact bound for D = 1 when
   n ≥ 9); for smaller n Real.log 0 = 0 is a junk value but it does not affect a limit.
   The limit value is if 1 < D then 0 else 2, matching D > 1 → 0 and D = 1 → 2.

10. The theorem's D ranges over D > 1 for the bounds and over D ≥ 1 for the limit, as in
    the text (D = 1 is the exact case).

11. No decimals or fractions appear in the module doc comment.
-/
