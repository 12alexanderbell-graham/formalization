import Mathlib

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ReaderPB

/-! ### Finite-N pressure -/

/-- Space `ℝ^N`. -/
abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- Law of the patterns: `⌊αN⌋` independent standard Gaussian vectors of `ℝ^N`. -/
noncomputable def patternLaw (N M : ℕ) : Measure (Fin M → E N) :=
  Measure.pi (fun _ : Fin M => stdGaussian (E N))

/-- `σ_N` on the unit sphere of `ℝ^N` (uniform probability measure: surface measure `toSphere`
of Lebesgue measure, normalised to total mass 1 by `cond`).  Points of `S_N` are `√N • y`. -/
noncomputable def sigmaUnit (N : ℕ) : Measure (Metric.sphere (0 : E N) 1) :=
  ProbabilityTheory.cond ((volume : Measure (E N)).toSphere) univ

/-- `H_N(x) = ∑_a φ(g^a · x / √N)`. -/
noncomputable def H (N M : ℕ) (φ : ℝ → ℝ) (g : Fin M → E N) (x : E N) : ℝ :=
  ∑ a : Fin M, φ (inner ℝ (g a) x / Real.sqrt N)

/-- `p_N = (1/N) log ∫_{S_N} exp(β H_N) dσ_N`, with `M_N = ⌊αN⌋₊` (α>0 so floor is Nat.floor).
The integral is over the unit sphere with x = √N y, i.e. over `S_N` with the uniform probability
measure. -/
noncomputable def p (α β : ℝ) (φ : ℝ → ℝ) (N : ℕ) (g : Fin ⌊α * N⌋₊ → E N) : ℝ :=
  (1 / (N : ℝ)) * Real.log
    (∫ y : Metric.sphere (0 : E N) 1,
      Real.exp (β * H N ⌊α * N⌋₊ φ g (Real.sqrt N • (y : E N))) ∂(sigmaUnit N))

/-! ### Brownian setup -/

/-- A "usual-conditions" Brownian setup: complete probability space, complete right-continuous
filtration indexed by `ℝ≥0`, adapted continuous process `B`, `B 0 = 0`, `B t - B s ⟂ F s`
and `B t - B s ~ N(0, t-s)`.  Universe fixed at `Type`.  Not constructed (Wiener measure is not in
Mathlib): the theorem quantifies over every such setup. -/
structure BMSetup where
  Ω : Type
  mΩ : MeasurableSpace Ω
  P : Measure Ω
  prob : IsProbabilityMeasure P
  F : Filtration ℝ≥0 mΩ
  complete : ∀ s : Set Ω, P s = 0 → ∀ t, MeasurableSet[F t] s
  rightCts : ∀ t, F t = ⨅ s : Ioi t, F s
  B : ℝ≥0 → Ω → ℝ
  adapted : Adapted F B
  start : ∀ ω, B 0 ω = 0
  cts : ∀ ω, Continuous (fun t => B t ω)
  indep : ∀ s t : ℝ≥0, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) P
  gauss : ∀ s t : ℝ≥0, s ≤ t → P.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t - s)

attribute [instance] BMSetup.mΩ BMSetup.prob

/-- Trial functions `𝒰`: measurable, nondecreasing, values in `[0,1]` on `[0,1]`
(extended to ℝ, only values on [0,1] are used). -/
def U : Set (ℝ → ℝ) :=
  {m | Measurable m ∧ MonotoneOn m (Icc 0 1) ∧ MapsTo m (Icc 0 1) (Icc 0 1)}

/-- `D_m(t) = ∫_t^1 m`. -/
noncomputable def D (m : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in t..1, m s

/-- `S(m) = ½ ∫_0^1 (1/D_m(t) - 1/(1-t)) dt` as an `ℝ≥0∞` lintegral over `[0,1)`.
`1/ofReal x` is `⊤` at `x ≤ 0`.  On `t<1`, `1/(1-t)` is finite and `D ≤ 1-t`, so the ENNReal
subtraction is exact (no truncation); `t=1` (null) is excluded.  Non-integrable ⇒ `⊤`. -/
noncomputable def S (m : ℝ → ℝ) : ℝ≥0∞ :=
  (1 / 2) * (∫⁻ t in Ico (0 : ℝ) 1,
    (1 / ENNReal.ofReal (D m t) - 1 / ENNReal.ofReal (1 - t)))

/-- Admissible controls for trial `m`: progressively measurable, with
`E ∫_0^1 m v² dt < ∞` (computed as an `ℝ≥0∞` lintegral, no junk). -/
def Admissible (W : BMSetup) (m : ℝ → ℝ) (v : ℝ≥0 → W.Ω → ℝ) : Prop :=
  MeasureTheory.IsStronglyProgressive W.F v ∧
    (∫⁻ ω, (∫⁻ t in Icc (0 : ℝ) 1,
      ENNReal.ofReal (m t * (v t.toNNReal ω) ^ 2) ∂volume) ∂W.P) < ∞

/-- Displayed functional `E[f(B_1 + ∫ m v) - ½ ∫ m v²]`.  Integrals are Bochner; for admissible
`v` they are genuine (f bounded measurable, cost integrable, `∫ m v` finite a.s. by Cauchy–Schwarz);
junk 0 only occurs for non-admissible `v`, which `V` excludes. -/
noncomputable def J (W : BMSetup) (f : ℝ → ℝ) (m : ℝ → ℝ) (v : ℝ≥0 → W.Ω → ℝ) : ℝ :=
  ∫ ω, (f (W.B 1 ω + ∫ t in Icc (0 : ℝ) 1, m t * v t.toNNReal ω)
    - (1 / 2) * ∫ t in Icc (0 : ℝ) 1, m t * (v t.toNNReal ω) ^ 2) ∂W.P

/-- `V_f(m)` as an `EReal`-valued supremum over admissible controls (nonempty: `v = 0`;
bounded above by `‖f‖∞`; `EReal` sup avoids `sSup` junk). -/
noncomputable def V (W : BMSetup) (f : ℝ → ℝ) (m : ℝ → ℝ) : EReal :=
  ⨆ v : {v : ℝ≥0 → W.Ω → ℝ // Admissible W m v}, ((J W f m v.1 : ℝ) : EReal)

/-- `𝒫(α,β,φ) = inf_{m∈𝒰} {α V_{βφ}(m) + S(m)}` in `EReal`; infinite entropy gives `⊤`. -/
noncomputable def calP (W : BMSetup) (α β : ℝ) (φ : ℝ → ℝ) : EReal :=
  ⨅ m : U, ((α : EReal) * V W (fun x => β * φ x) m.1 + ENNReal.toEReal (S m.1))

/-- Main theorem: `𝒫` is a real number `P`, `E p_N → P`, and `p_N → P` in probability. -/
theorem reading_main (W : BMSetup) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (φ : ℝ → ℝ) (hφc : Continuous φ) (hφb : ∃ C, ∀ x, |φ x| ≤ C) :
    ∃ P : ℝ, calP W α β φ = (P : EReal) ∧
      Tendsto (fun N : ℕ => ∫ g, p α β φ N g ∂(patternLaw N ⌊α * N⌋₊)) atTop (𝓝 P) ∧
      ∀ ε > 0, Tendsto (fun N : ℕ => patternLaw N ⌊α * N⌋₊ {g | ε ≤ |p α β φ N g - P|})
        atTop (𝓝 0) := by
  sorry

end ReaderPB

/-
AMBIGUITIES AND CHOICES
* Finiteness of 𝒫: asserted (`∃ P : ℝ, calP = ↑P`), because |V| ≤ ‖f‖∞, m ≡ 1 gives S = 0 and the
  paper's bounds α E f(G) ≤ 𝒫 ≤ α log E e^f; it is a consequence of the paper's claim, not assumed.
  Infimum lives in EReal so infinite-entropy trials contribute ⊤ without junk.
* S_N: sphere of radius √N (‖x‖²=N); σ_N = uniform probability (normalised `toSphere` of Lebesgue,
  pushed by y ↦ √N y; integral is taken over the unit sphere with the substitution).  N=0: unit
  sphere empty, toSphere = 0, cond gives 0 measure, integral 0, log 0 = 0, and 1/0 = 0 in Lean,
  so p_0 = 0 (paper silent; irrelevant to the limit).  If ⌊αN⌋=0, H=0, integral 1, p=0.
* Patterns: law Measure.pi of stdGaussian (variance-1 isotropic) on EuclideanSpace; not a shared
  probability space across N.  Convergence in probability is stated via the marginal laws
  (law{|p_N - P| ≥ ε} → 0), equivalent to convergence in probability under any coupling since the
  limit is deterministic.  Measure of a possibly non-measurable set is outer measure (p_N is in
  fact measurable).  E p_N is a Bochner integral; p_N is bounded by (M/N)β‖φ‖∞ so no junk.
* ⌊αN⌋ is Nat.floor (α>0).  Sign: p_N = +(1/N) log Z (positive log-partition).  Limit over all N
  (N ≥ 1 equivalent).  φ ∈ C_b: Continuous + bounded by hypotheses; β>0, α>0.
* 𝒰: m : ℝ → ℝ measurable, MonotoneOn/MapsTo on [0,1].  Requiring global measurability (not just on
  [0,1]) loses nothing (extend by constants).
* D_m(t) as an interval integral (m bounded measurable, so integrable: no junk).  S(m): ENNReal
  lintegral over [0,1); truncated subtraction harmless since 1/(1-t)<∞ and D ≤ 1-t; point t=1 null.
  Non-integrable integrand gives S = ⊤ (lintegral has no junk).  Factor ½ outside.
* Brownian motion: not constructed.  `BMSetup` is a complete probability space with complete,
  right-continuous filtration (ℝ≥0), adapted continuous B, B_0=0, increments independent of F_s and
  N(0,t-s).  The theorem is stated for EVERY such setup (universe Type; a canonical one exists but is
  not shown, so the statement could be vacuous only if none exist, which is false mathematically).
  Result should not depend on the setup (values are law-determined with usual filtrations); a smaller
  filtration (generated by B, unaugmented) is the other reading and is expected to give the same V.
* Controls: v : ℝ≥0 → Ω → ℝ strongly progressively measurable w.r.t. F, with
  E ∫_0^1 m v² dt < ∞ (lintegral of ofReal(m v²), m ≥ 0 on [0,1]).  Time grid restricted to [0,1]
  by integrating over Icc 0 1.  The set contains v = 0 so is nonempty; V is a EReal iSup, no sSup junk.
  ∫ m v dt is finite a.s. by Cauchy–Schwarz; junk (0) on a null set at worst.
* The Bochner integral in J is genuine (bounded measurable f∘…, integrable cost).
* Integrals/⨅ followed by plus or minus are parenthesised.
-/
