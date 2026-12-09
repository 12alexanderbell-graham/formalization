import Mathlib

/-!
# Blind reading A: the free energy of the spherical random perceptron (Theorem `thm:main`)

Source: `sources/excerpts.tex` (paper.tex lines 24-95). Every definition below is written
from that excerpt; the only Mathlib notion of Brownian motion used is the predicate
`ProbabilityTheory.IsBrownianReal` (finite-dimensional laws of Brownian motion + a.s.
continuous paths), applied to a process on an arbitrary probability space that the
theorem quantifies over.
-/

open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace ReaderPA

/-! ## The spherical model at size `N` -/

/-- `M_N = ⌊α N⌋` (natural-number floor; `α > 0` in the theorem, so no clamping occurs). -/
def M (α : ℝ) (N : ℕ) : ℕ := ⌊α * N⌋₊

/-- Configuration space `ℝ^N` with its Euclidean norm. -/
abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- `S_N = {x ∈ ℝ^N : ‖x‖² = N}`. -/
def S (N : ℕ) : Set (E N) := {x | ‖x‖ ^ 2 = (N : ℝ)}

/-- The uniform probability measure on the *unit* sphere of `ℝ^N`: Lebesgue's cone
(= surface) measure `volume.toSphere`, normalized by its total mass. For `N ≥ 1` the total
mass is `N · vol(B(0,1)) ∈ (0,∞)`, so this is a probability measure. For `N = 0` the unit
sphere is empty, the measure is `0`, and `0⁻¹ • 0 = ⊤ • 0 = 0`. -/
def unitSphereUnif (N : ℕ) : Measure (sphere (0 : E N) 1) :=
  ((volume : Measure (E N)).toSphere Set.univ)⁻¹ • (volume : Measure (E N)).toSphere

/-- `σ_N`: the uniform probability measure on `S_N`, the push-forward of the uniform
measure on the unit sphere under the dilation `x ↦ √N x` (a continuous, hence measurable,
map; the image of the unit sphere is exactly `S_N` when `N ≥ 1`). -/
def sigma (N : ℕ) : Measure (E N) :=
  (unitSphereUnif N).map (fun x : sphere (0 : E N) 1 => Real.sqrt N • (x : E N))

/-- Patterns at size `N`: `g a i` is coordinate `i` of the pattern `g^{a+1} ∈ ℝ^N`,
`a < M_N`. -/
abbrev Patterns (α : ℝ) (N : ℕ) := Fin (M α N) → Fin N → ℝ

/-- Law of the patterns: all `M_N · N` coordinates i.i.d. standard Gaussian `N(0,1)`, i.e.
`g^1, …, g^{M_N}` independent standard Gaussian vectors in `ℝ^N`. -/
def patternLaw (α : ℝ) (N : ℕ) : Measure (Patterns α N) :=
  Measure.pi fun _ : Fin (M α N) => Measure.pi fun _ : Fin N => gaussianReal 0 1

/-- `H_N(x) = ∑_{a=1}^{M_N} φ(g^a · x / √N)`. -/
def H (α : ℝ) (φ : ℝ →ᵇ ℝ) (N : ℕ) (g : Patterns α N) (x : E N) : ℝ :=
  ∑ a : Fin (M α N), φ ((∑ i : Fin N, g a i * x i) / Real.sqrt N)

/-- `p_N = (1/N) log ∫_{S_N} e^{β H_N(x)} dσ_N(x)` (positive log-partition sign convention).
The integrand is continuous and bounded by `e^{β M_N ‖φ‖}`, so integrable for the finite
measure `σ_N`; for `N ≥ 1` the integral is `≥ e^{-β M_N ‖φ‖} > 0`, so `Real.log` sees a
positive argument. Junk only at `N = 0`: `σ_0 = 0`, the integral is `0`, `log 0 = 0`,
`1/0 = 0`, so `p_0 = 0`; irrelevant to the limit `N → ∞`. When `M_N = 0` (and `N ≥ 1`),
`H_N = 0`, the integral is `σ_N(S_N) = 1` and `p_N = 0`, as it should. -/
def pN (α β : ℝ) (φ : ℝ →ᵇ ℝ) (N : ℕ) (g : Patterns α N) : ℝ :=
  (1 / (N : ℝ)) * Real.log (∫ x in S N, Real.exp (β * H α φ N g x) ∂(sigma N))

/-! ## The variational formula -/

/-- `𝒰`: nondecreasing measurable `m : [0,1] → [0,1]`. We represent `m` as a function
`ℝ → ℝ` that is measurable, nondecreasing on `[0,1]` and maps `[0,1]` into `[0,1]`; values
outside `[0,1]` are never used below (every such `m` on `[0,1]` extends measurably to `ℝ`). -/
def U : Set (ℝ → ℝ) :=
  {m | Measurable m ∧ MonotoneOn m (Set.Icc 0 1) ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, m t ∈ Set.Icc 0 1}

/-- `D_m(t) = ∫_t^1 m(s) ds` (an honest integral for `m ∈ 𝒰`, `t ∈ [0,1]`: `m` is
measurable and bounded on `[t,1]`). -/
def D (m : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in t..1, m s

/-- The entropy integrand on `t ∈ [0,1)`, valued in `[0,∞]`: `+∞` when `D_m(t) = 0`
(the convention `1/0 = +∞`, and `1/(1-t)` is finite for `t < 1`), and otherwise the real
number `1/D_m(t) - 1/(1-t)`, which is `≥ 0` for `m ∈ 𝒰` because `0 < D_m(t) ≤ 1 - t`
(as `m ≤ 1`); so `ENNReal.ofReal` never clamps a negative value for `m ∈ 𝒰`. No `ENNReal`
truncated subtraction is used. -/
def entropyIntegrand (m : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  if D m t = 0 then ⊤ else ENNReal.ofReal (1 / D m t - 1 / (1 - t))

/-- `S(m) = ½ ∫_0^1 (1/D_m(t) - 1/(1-t)) dt` as a nonnegative extended (lower Lebesgue)
integral in `[0,∞]`. The single point `t = 1` (where the integrand would be `∞ - ∞`) is
null and excluded. If the integrand is not integrable, `S(m) = ∞` (no junk). -/
def entropy (m : ℝ → ℝ) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) * ∫⁻ t in Set.Ico (0 : ℝ) 1, entropyIntegrand m t

section Control

variable {Ω : Type} [MeasurableSpace Ω]

/-- The natural filtration `F_t = σ(B_s : s ≤ t)` of the Brownian motion `B` (indexed by
`t ∈ ℝ≥0`), given everywhere-measurability of each `B_t`. -/
def bmFiltration (B : ℝ≥0 → Ω → ℝ) (hBm : ∀ t, Measurable (B t)) : Filtration ℝ≥0 ‹_› :=
  Filtration.natural B fun t => (hBm t).stronglyMeasurable

/-- Admissible controls: real processes `v`, progressively measurable for the natural
filtration of `B`, with finite expected displayed cost `E ∫_0^1 m(t) v_t² dt < ∞`
(computed as a `[0,∞]`-valued iterated lower integral; `m ≥ 0` on `[0,1]` so `ofReal`
does not clamp). -/
def Admissible (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hBm : ∀ t, Measurable (B t))
    (m : ℝ → ℝ) (v : ℝ≥0 → Ω → ℝ) : Prop :=
  IsProgressive (bmFiltration B hBm) v ∧
    (∫⁻ ω, (∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (m t * v t.toNNReal ω ^ 2)) ∂P) < ⊤

/-- The displayed payoff `E_B[ f(B_1 + ∫_0^1 m(t) v_t dt) - ½ ∫_0^1 m(t) v_t² dt ]`.
For admissible `v` the cost is a.s. finite, hence (Cauchy–Schwarz with `∫ m ≤ 1`) the
drift integral is a.s. finite; on the null set where a time integral diverges Mathlib's
Bochner integral returns `0`, which does not affect the expectation. The outer integrand
is bounded above by `‖f‖` and is integrable (finite expected cost, bounded `f`). -/
def payoff (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ) (m : ℝ → ℝ)
    (v : ℝ≥0 → Ω → ℝ) : ℝ :=
  ∫ ω, (f (B 1 ω + ∫ t in (0 : ℝ)..1, m t * v t.toNNReal ω)
        - 1 / 2 * ∫ t in (0 : ℝ)..1, m t * v t.toNNReal ω ^ 2) ∂P

/-- `V_f(m) = sup_v payoff`, the supremum taken in `EReal` over admissible controls, so it
has no junk value: it would be `⊥` on an empty set and `⊤` if unbounded. Neither happens
for bounded `f` and `m ∈ 𝒰`: `v ≡ 0` is admissible (so `V ≥ E f(B_1) > -∞`) and every
payoff is `≤ ‖f‖_∞`. -/
def V (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hBm : ∀ t, Measurable (B t)) (f : ℝ → ℝ)
    (m : ℝ → ℝ) : EReal :=
  ⨆ (v : ℝ≥0 → Ω → ℝ) (_ : Admissible P B hBm m v), (payoff P B f m v : EReal)

/-- `𝒫(α, β, φ) = inf_{m ∈ 𝒰} {α V_{βφ}(m) + S(m)}`, computed in `EReal`. A trial with
`S(m) = ∞` gives `α V + ⊤ = ⊤` (since `V ≠ ⊥`), i.e. "trials of infinite entropy have value
`+∞`"; they never lower the infimum. The index set is nonempty (`m ≡ 1` has `S = 0`). -/
def freeEnergy (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hBm : ∀ t, Measurable (B t))
    (α β : ℝ) (φ : ℝ →ᵇ ℝ) : EReal :=
  ⨅ m ∈ U, ((α : EReal) * V P B hBm (fun x => β * φ x) m + (entropy m : EReal))

end Control

/-- **Theorem `thm:main`.** For every `α, β > 0` and `φ ∈ C_b(ℝ;ℝ)`, and for any standard
Brownian motion `B` (on any probability space, with its natural filtration), the variational
value `𝒫(α,β,φ)` is a real number `Pval`, `E p_N → Pval`, and `p_N → Pval` in probability. -/
theorem reading_main (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (φ : ℝ →ᵇ ℝ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t)) :
    ∃ Pval : ℝ, freeEnergy P B hBm α β φ = (Pval : EReal) ∧
      Tendsto (fun N : ℕ => ∫ g, pN α β φ N g ∂(patternLaw α N)) atTop (𝓝 Pval) ∧
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun N : ℕ => patternLaw α N {g | ε ≤ |pN α β φ N g - Pval|}) atTop (𝓝 0) := by
  sorry

end ReaderPA

end

/-
## Choices and ambiguities (reader A)

* Sphere and σ_N. `S_N = {‖x‖² = N}` (radius √N), as in the source. σ_N is the uniform
  *probability* measure: Mathlib's `volume.toSphere` (cone measure of Lebesgue measure on the
  unit sphere, which is the rotation-invariant surface measure) divided by its total mass, then
  dilated by √N. The integral over `S_N` is written as a set integral `∫ x in S N` w.r.t. σ_N
  (σ_N is carried by S_N for N ≥ 1, so the restriction is harmless and literal).
* N = 0: S_0 = {0} but Mathlib's unit sphere of ℝ^0 is empty, so σ_0 = 0 and p_0 = 0 (junk:
  log 0 = 0, 1/0 = 0). The limit is along `atTop` on ℕ, so N = 0 (or any finite set of N) is
  irrelevant. ⌊αN⌋ = 0 (small N) gives H_N = 0 and p_N = 0, the correct value.
* Patterns: i.i.d. N(0,1) coordinates (`gaussianReal 0 1`, variance 1), product measure over
  the M_N·N coordinates; M_N = ⌊αN⌋₊ (`Nat.floor`). Each N has its own pattern space; E p_N
  and convergence in probability depend only on the law of p_N at each N, so no coupling across
  N is needed or assumed. Convergence in probability is written out: for every ε > 0,
  `P_N(|p_N − 𝒫| ≥ ε) → 0`. `E p_N` is a Bochner integral; p_N is bounded
  (|p_N| ≤ (M_N/N) β ‖φ‖) and continuous in g, so it is integrable — no junk.
* Sign convention: p_N = (1/N) log Z_N with Z_N = ∫ e^{+βH_N} dσ_N, as stated.
* Brownian motion: Mathlib only has the predicate `IsBrownianReal B P` (finite-dimensional laws
  of BM + a.s. continuous paths, time index ℝ≥0), not an existence construction (Kolmogorov
  extension is not in Mathlib). I do NOT construct BM; the theorem is universally quantified
  over a measurable space Ω, a measure P and a process B with `IsBrownianReal B P` (which forces
  P to be a probability measure) plus `∀ t, Measurable (B t)` (needed to form Mathlib's
  `Filtration.natural`; every BM has such a version, so this is satisfiable). Since BM exists
  mathematically, the hypotheses are not contradictory; but a Lean proof would have to cope with
  arbitrary such B, which is fine because V_f(m) depends only on the law of B when the
  filtration is the natural one.
* Filtration: "usual filtration" read as the natural filtration F_t = σ(B_s, s ≤ t), not
  augmented, not right-continuous. Progressively measurable processes for the augmented
  (equivalently, by Blumenthal, the usual-conditions) filtration agree dt⊗P-a.e. with ones
  progressive for the raw natural filtration, so V is unchanged by this choice. A larger
  filtration (extra independent randomness, weak formulation) is also standardly expected not
  to change the value, but I did not use it.
* Controls: real processes v : ℝ≥0 → Ω → ℝ, `IsProgressive` (Mathlib's measurable progressive
  measurability; `ProgMeasurable` is deprecated) w.r.t. the natural filtration, with
  `E ∫_0^1 m(t) v_t² dt < ∞` ("finite expected displayed cost", the cost term in the display,
  without the ½). Only the restriction of v to [0,1] matters.
* V's supremum lives in EReal: no junk on empty/unbounded sets (⊥/⊤); the set is nonempty
  (v ≡ 0) and bounded by ‖f‖, so V is in fact real, but this is not assumed.
* Entropy: [0,∞]-valued lower integral over [0,1), with 1/0 = +∞ implemented by an explicit
  case split (D_m(t) = 0 ↦ ⊤); no truncated subtraction; non-integrable ↦ S = ∞.
* Infimum: in EReal over m ∈ 𝒰; S(m) = ∞ ⇒ the trial value is ⊤ (EReal: ⊤ + x = ⊤ for x ≠ ⊥,
  and α V ≠ ⊥). Trials with m = 0 near 1 or anywhere are allowed ("no condition that m = 1 near
  1").
* Finiteness: the statement ASSERTS 𝒫 is a real number (∃ 𝒫 : ℝ, freeEnergy = ↑𝒫), since the
  theorem identifies it with the limit of real numbers E p_N and the limit in probability of
  real random variables; the paper also gives α E f(G) ≤ 𝒫 ≤ α log E e^{f(G)}. This is part of
  the conclusion, not a hypothesis.
* f = βφ is written `fun x => β * φ x`; `|V_f| ≤ ‖f‖` is not used or assumed.
* Limit over all N ∈ ℕ along `atTop` (equivalently N ≥ 1).
-/
