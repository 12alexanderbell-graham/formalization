import Mathlib

/-! Target O, run 2026-12-02T0028Z: readers A, B, C of lpdim, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0028Z/O/lpdim/A/reading.lean

/-!
# Reader A: subpolynomial dimension reduction in `L_p` (O70)

Blind reading of the definition of `d_p(n,D)` and of Theorem 1.1 of
"Subpolynomial dimension reduction in L_p".
-/

open MeasureTheory Filter Topology

namespace ReaderA

/-- The real space `ℓ_p^d`: `ℝ^d` with the `p`-norm. -/
abbrev Ellp (p : ℝ) (d : ℕ) : Type := PiLp (ENNReal.ofReal p) (fun _ : Fin d => ℝ)

/-- `d` is admissible for `d_p(n,D)`: every `n`-point subset `{x_1,…,x_n}` of any real `L_p`
space (here: `L_p(Ω,μ)` for every measure space `(Ω, μ)` with `Ω : Type`) admits images
`y_1,…,y_n ∈ ℓ_p^d` and a number `s > 0` with
`s‖x_i - x_j‖_p ≤ ‖y_i - y_j‖_p ≤ D s ‖x_i - x_j‖_p` for all `i, j`. -/
def Admissible (p : ℝ) (n : ℕ) (D : ℝ) (d : ℕ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (x : Fin n → Lp ℝ (ENNReal.ofReal p) μ),
    Function.Injective x →
    ∃ (y : Fin n → Ellp p d) (s : ℝ), 0 < s ∧
      ∀ i j : Fin n, s * ‖x i - x j‖ ≤ ‖y i - y j‖ ∧ ‖y i - y j‖ ≤ D * s * ‖x i - x j‖

/-- `d_p(n,D) = m` means: `m` is the least integer `d` that is admissible. -/
def IsDp (p : ℝ) (n : ℕ) (D : ℝ) (m : ℕ) : Prop :=
  IsLeast {d : ℕ | Admissible p n D d} m

/-- The exponent `γ(p)`: `2 - p` for `1 < p < 2`, and `1 - 2/p` for `2 < p < ∞`
(the value at `p = 2` is never used: all statements assume `p ≠ 2`). -/
noncomputable def gamma (p : ℝ) : ℝ := if p < 2 then 2 - p else 1 - 2 / p

/-- Theorem 1.1, first display: for `D > 1` there is `C_{p,D}` such that for every `n ≥ 2`,
`log n / log(1+2D) ≤ d_p(n,D) ≤ exp(C_{p,D} (log n)^{γ(p)})`.
The lower bound is stated for every admissible `d` (so for the least one), the upper bound
as the existence of an admissible `d` below it (so the least one is below it too). -/
theorem readingMainBounds (p : ℝ) (hp : 1 < p) (hp2 : p ≠ 2) (D : ℝ) (hD : 1 < D) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      (∀ d : ℕ, Admissible p n D d → Real.log n / Real.log (1 + 2 * D) ≤ d) ∧
      (∃ d : ℕ, Admissible p n D d ∧ (d : ℝ) ≤ Real.exp (C * (Real.log n) ^ gamma p)) := sorry

/-- Theorem 1.1, second display (exact embeddings, `D = 1`), for `n ≥ 9`:
`⌊(n-1)/4⌋^2 ≤ d_p(n,1) ≤ (n choose 2)`. -/
theorem readingExactBounds (p : ℝ) (hp : 1 < p) (hp2 : p ≠ 2) (n : ℕ) (hn : 9 ≤ n) :
    (∀ d : ℕ, Admissible p n 1 d → ((n - 1) / 4) ^ 2 ≤ d) ∧
    (∃ d : ℕ, Admissible p n 1 d ∧ d ≤ n.choose 2) := sorry

/-- Theorem 1.1, the limit, case `D > 1`: `d_p(n,D)` exists for every `n ≥ 2` (and is positive),
and `log d_p(n,D) / log n → 0`. -/
theorem readingLimitGt (p : ℝ) (hp : 1 < p) (hp2 : p ≠ 2) (D : ℝ) (hD : 1 < D) :
    ∃ dp : ℕ → ℕ, (∀ n : ℕ, 2 ≤ n → IsDp p n D (dp n) ∧ 0 < dp n) ∧
      Tendsto (fun n : ℕ => Real.log (dp n) / Real.log n) atTop (𝓝 0) := sorry

/-- Theorem 1.1, the limit, case `D = 1`: `log d_p(n,1) / log n → 2`. -/
theorem readingLimitOne (p : ℝ) (hp : 1 < p) (hp2 : p ≠ 2) :
    ∃ dp : ℕ → ℕ, (∀ n : ℕ, 2 ≤ n → IsDp p n 1 (dp n) ∧ 0 < dp n) ∧
      Tendsto (fun n : ℕ => Real.log (dp n) / Real.log n) atTop (𝓝 2) := sorry

end ReaderA

/-
Ambiguities and choices (Reader A, O70).

1. "Any L_p space": all real `L_p(Ω, μ)` = `MeasureTheory.Lp ℝ (ENNReal.ofReal p) μ` for every
   measurable space `Ω : Type` (universe 0) and every measure `μ` (no σ-finiteness imposed, since the
   text imposes none). A definition cannot quantify over all universes; universe 0 already contains
   every `ℓ_p^m` (counting measure on `Fin m`), and the text's Lemma (exact-upper) says restricting the
   inputs to the spaces `ℓ_p^m` gives the same quantity, so this choice does not change `d_p(n,D)`.
   The `L_p` norm is Mathlib's (`(∫|f|^p)^{1/p}` for `0 < p < ∞`); `p` is real with `1 < p`, so
   `p < ∞` is automatic and `ENNReal.ofReal p` is the true exponent.

2. "n-point subset {x_1,…,x_n}": an injective family `x : Fin n → L_p`. A family with repetitions
   is not an `n`-point set. If an `L_p` space has fewer than `n` points the condition is vacuous there.

3. The images `y_i` are arbitrary (no linearity, no continuity), as the text says; `s` is a real
   number `> 0`; the inequalities are required for all `i, j` (including `i = j`, trivially).

4. `ℓ_p^d` = `PiLp (ENNReal.ofReal p) (Fin d → ℝ)`; `d = 0` is allowed as an integer but is never
   admissible for `n ≥ 2` (two distinct points cannot collapse when `s > 0`).

5. Least integer: no `Nat.find`/`sInf` is used. Lower bounds are stated for every admissible `d`
   (equivalent to the bound for the least one); upper bounds as existence of an admissible `d`
   below the bound (equivalent to the least one being below it, and it also gives existence of the
   least one). For the limit, which needs `d_p(n,D)` as a function of `n`, I assert the existence
   of a function `dp` with `dp n` the least admissible integer for every `n ≥ 2`, plus `0 < dp n`
   (a consequence, stated so that `Real.log (dp n)` is visibly of a positive number), and the limit.
   Values of `dp` at `n < 2`, and `log n = 0` at `n = 1`, do not affect a limit along `atTop`.

6. `p ≠ 2` is a hypothesis of the whole theorem ("Fix 1 < p < ∞, p ≠ 2"), so it is kept in all
   four statements, including the limit (the text says the limit holds "consequently").

7. Quantifiers in the first display: for fixed `p` and `D > 1`, one constant `C` (any real; the text
   only says `C_{p,D} < ∞`) works for every `n ≥ 2`. `(log n)^{γ(p)}` is `Real.rpow` of `log n > 0`
   (since `n ≥ 2`), so no negative base; `log(1 + 2D) > 0` since `D > 1`, so no division by zero.
   `γ(p)` is `2 - p` if `p < 2` and `1 - 2/p` otherwise; `2/p` has `p > 1`.

8. Exact bounds: `⌊(n-1)/4⌋` is natural-number division of `n - 1`, with `n ≥ 9` so the ℕ subtraction
   is exact; `binom n 2` is `Nat.choose n 2`. These use `D = 1` in the definition.

9. The definition allows any real `D`; the text defines `d_p(n,D)` for `D ≥ 1` and `n ≥ 2`, and all
   statements here use only `D > 1` or `D = 1` and `n ≥ 2`.
-/

-- ===== reader B: runs/2026-12-02T0028Z/O/lpdim/B/reading.lean

/-!
# Reading of "Subpolynomial dimension reduction in L_p" (O70)
-/

open MeasureTheory Filter Topology

namespace ReaderB

/-- The `ℓ_p^d` norm `(∑ |y_k|^p)^(1/p)`, with `p > 0` (all bases are non-negative). -/
noncomputable def lpNorm (p : ℝ) {d : ℕ} (y : Fin d → ℝ) : ℝ :=
  (∑ k, |y k| ^ p) ^ (1 / p)

/-- `Embeds p D n d`: for every measure space (in `Type`) and every `n`-point subset, given as
an injective family `x` in the real `L_p`, there are images in `ℓ_p^d` and `s > 0` with
`s‖x_i - x_j‖ ≤ ‖y_i - y_j‖ ≤ D s ‖x_i - x_j‖`. The instance binder `Fact (1 ≤ p)` is needed
for the norm on `Lp`; for `1 < p` it is always available, so it is no restriction. -/
def Embeds (p D : ℝ) (n d : ℕ) : Prop :=
  ∀ (α : Type) [MeasurableSpace α] (μ : Measure α) [Fact (1 ≤ ENNReal.ofReal p)]
    (x : Fin n → Lp ℝ (ENNReal.ofReal p) μ), Function.Injective x →
      ∃ (y : Fin n → (Fin d → ℝ)) (s : ℝ), 0 < s ∧ ∀ i j,
        s * ‖x i - x j‖ ≤ lpNorm p (y i - y j) ∧ lpNorm p (y i - y j) ≤ D * s * ‖x i - x j‖

/-- `γ(p)`. -/
noncomputable def gamma (p : ℝ) : ℝ := if p < 2 then 2 - p else 1 - 2 / p

/-- Theorem 1.1, displayed bounds for `D > 1`: `d_p(n,D)` is the least `d` with `Embeds`;
so "the lower bound holds for the least `d`" is "it holds for every `d` with the property", and
"the upper bound" is "some `d` with the property satisfies it" (which also gives existence). -/
theorem readingBoundsD (p : ℝ) (hp : 1 < p) (hp2 : p ≠ 2) (D : ℝ) (hD : 1 < D) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      (∀ d : ℕ, Embeds p D n d → Real.log n / Real.log (1 + 2 * D) ≤ d) ∧
      ∃ d : ℕ, Embeds p D n d ∧ (d : ℝ) ≤ Real.exp (C * Real.log n ^ gamma p) := sorry

/-- Theorem 1.1, exact embeddings, `n ≥ 9`. -/
theorem readingExact (p : ℝ) (hp : 1 < p) (hp2 : p ≠ 2) :
    ∀ n : ℕ, 9 ≤ n →
      (∀ d : ℕ, Embeds p 1 n d → ((⌊((n : ℝ) - 1) / 4⌋₊ : ℕ) : ℝ) ^ 2 ≤ d) ∧
      ∃ d : ℕ, Embeds p 1 n d ∧ d ≤ n.choose 2 := sorry

/-- Theorem 1.1, the limit, for every choice `dd n` of the least dimension. -/
theorem readingLimit (p : ℝ) (hp : 1 < p) (hp2 : p ≠ 2) (D : ℝ) (hD : 1 ≤ D)
    (dd : ℕ → ℕ) (hdd : ∀ n : ℕ, 2 ≤ n → IsLeast {d : ℕ | Embeds p D n d} (dd n)) :
    (∀ n : ℕ, 2 ≤ n → 1 ≤ dd n) ∧
    Tendsto (fun n : ℕ => Real.log (dd n) / Real.log n) atTop
      (𝓝 (if D = 1 then (2 : ℝ) else 0)) := sorry

/-!
## Ambiguities and choices

* "Any `L_p` space": all measure spaces `(α, μ)` with `α : Type` (universe 0). The text says the
  same quantity results from restricting to `ℓ_p^m`, which lives in `Type`, so nothing is lost.
  `L_p` is Mathlib's `Lp ℝ (ENNReal.ofReal p) μ` (real scalars, classes of functions).
* "`n`-point subset": an injective family `Fin n → L_p`.
* Target norm: written explicitly as `lpNorm`, a real power of a sum of non-negative terms
  (`|y k|^p` with `p > 1`, no negative rpow base; exponent `1/p` with `p ≠ 0`).
* "The least integer `d`": existence is part of the claim, so I never use `sInf`/`Nat.find`.
  Lower bounds say "every `d` with the property", upper bounds say "some `d` with the property
  satisfies the bound"; since the property is monotone in `d` (pad with zeros), together these
  mean the same as bounds on the least `d`. The limit takes an arbitrary function `dd` of
  least elements (`IsLeast`), vacuous only if no least element exists, which the first two
  theorems exclude.
* `C_{p,D}` is a real number, chosen after `p, D` and before `n`.
* `Real.log n` for `n ≥ 2` is positive; `Real.log (1+2D) > 0`; `log n ^ γ` is an `rpow` with
  non-negative base. `1 - 2/p` has `p > 1`. In the limit, `Real.log (dd n)` with `dd n = 0`
  would be a junk zero, so I add the conjunct `1 ≤ dd n` (true: follows from the lower bounds).
* `⌊(n-1)/4⌋` is `Nat.floor` of the real number `(n-1)/4`, with `n ≥ 9` (no truncation in `n-1`
  since `n` is cast first).
* The limit is stated with value `2` if `D = 1` and `0` if `D > 1` (hypothesis `1 ≤ D`, where
  the text has `D ≥ 1`); for `p = 2` the text does not assert the theorem, so `p ≠ 2`.
-/

end ReaderB

-- ===== reader C: runs/2026-12-02T0028Z/O/lpdim/C/reading.lean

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
