# Hostile referee report: target O, family 222, spherical perceptron (run 2026-12-09T1228Z)

**Verdict: yes-with-named-caveats.** The frozen statement `OAI.SphericalPerceptronFreeEnergy.main` says what Theorem 1.1
(`thm:main`) says. The caveats are one modelling choice (B is the coordinate process on C(ℝ≥0,ℝ) with the usual
augmentation of its natural filtration) and several junk values that are either never reached or reached only on null
sets (findings 1-9). No finding changes the claim. All three blind readings differ from the frozen statement only in
how they set up Brownian motion and filtrations. Equivalence in both directions depends on one probabilistic lemma,
invariance of V_f(m) under change of filtration, which Mathlib at the pin cannot prove. It has no stochastic
integration, no Itô formula, no Girsanov theorem and no Blumenthal 0-1 law.

Files and versions checked:
- Paper: `sources/excerpts.tex` (paper.tex lines 24-95).
- Frozen statement: `/home/claude/oai/lean/ComparatorChallenges/PerceptronFreeEnergy.lean` (111 lines). Scope
  document: `/home/claude/oai/lean/docs/222.md` (line 14: "proves the variational formula … variational value is
  finite and … converges … in expectation and in probability". This matches the statement's conclusion).
- Mathlib at the pin: commit d13f23b7 (2026-09-24).

Compilation (this referee, `lake env lean -DautoImplicit=false`): the frozen file and A, B and C all compile with exit
code 0. The only warning in each is `declaration uses 'sorry'`, on the main theorem.

Reference points in Mathlib:
- `IsBrownianReal` = fdd laws `projectiveFamily` (via `HasLaw`) + a.s. continuous paths
  (`Probability/BrownianMotion/Basic.lean:76-78, 302-304`).
- There is no construction of Wiener measure, no stochastic integral, no Itô formula, no Girsanov theorem and no
  Blumenthal 0-1 law (grep finds none). The weak Markov property is present (`IsPreBrownianReal.indepFun_shift`,
  `Basic.lean:253`).
- `Filtration` requires `seq i ≤ m` (`Probability/Process/Filtration.lean:50-54`).
- `IsProgressive` / `IsStronglyProgressive`: `Probability/Process/Adapted.lean:192, 262`.
- `Measure.toSphere` is the cone measure `dim E • μ(Ioo 0 1 • s)`, with total mass `dim E * μ(ball 0 1)`
  (`MeasureTheory/Constructions/HaarToSphere.lean:51, 87`).
- `Measure.comap` returns 0 unless f is injective and maps measurable sets to null-measurable sets
  (`MeasureTheory/Measure/Comap.lean:64-70`).
- `Real.sSup` of an empty set or a set not bounded above is 0 (`Algebra/Order/Archimedean/Real/Basic.lean:168, 183`).
- `EReal.coe_add_top` (`Data/EReal/Operations.lean:108`).
- `TendstoInMeasure` uses `ε ≤ edist` (`MeasureTheory/Function/ConvergenceInMeasure.lean:57`).
- `Measure.completion` (`MeasureTheory/Measure/NullMeasurable.lean:468`).
- Doob-Dynkin: `Measurable.exists_eq_measurable_comp` (`MeasureTheory/Function/FactorsThrough.lean:77`).
- `stdGaussian` and `stdGaussian_eq_map_pi_orthonormalBasis` (`Probability/Distributions/Gaussian/Multivariate.lean:65, 144`).
- `iIndepFun_iff_map_fun_eq_pi_map` (`Probability/Independence/Basic.lean:859`).
- `Measure.infinitePi` (`Probability/ProductMeasure.lean:355`).

All line numbers below without a file name refer to the frozen file.

---

## Numbered findings (frozen statement against the paper)

**1. `entropy`: ENNReal truncated subtraction is exact, except at t = 1, which is null. Severity: harmless junk.**
Evidence: lines 57-62. `tailIntegral m t = ∫ s in Ici t, m s ∂timeLaw`. Since 0 ≤ m ≤ 1 (lines 50-51) and timeLaw
gives `Ici t` = [t,1] mass 1 − t, we have 0 ≤ D_m(t) ≤ 1 − t. Hence `(ofReal D)⁻¹ ≥ (ofReal (1−t))⁻¹`.
- For t < 1 the subtrahend is finite, so `a − b` is the true difference. When D = 0 it is `⊤ − b = ⊤`, matching the
  paper's 1/0 = +∞ (excerpts l.39).
- At t = 1 it is `⊤ − ⊤ = 0` (tsub). The paper's integrand is undefined there (∞ − ∞), but {1} is timeLaw-null.

`lintegral` has no junk: a non-integrable integrand gives ⊤, so S(m) = +∞ exactly as the paper says. The `/ 2` is
outside the parenthesised `∫⁻` (line 61 `(`, line 62 `) / 2`), so the parenthesisation is correct. timeLaw
(line 55) is not the junk 0 of `comap`: `Subtype.val` on `unitInterval` is injective and sends measurable sets to
measurable sets (Comap.lean:64-70). It is Lebesgue measure on [0,1].

**2. `controlPayoff`: inner time integral (Bochner). Severity: harmless junk (P-null).**
Evidence: line 87, `∫ t, m t * v t ω ∂timeLaw`. It returns 0 when t ↦ m v(·,ω) is not integrable. By Cauchy-Schwarz
with weight m, ∫ m|v| ≤ (∫ m)^{1/2}(∫ m v²)^{1/2}. The right side is finite for P-a.e. ω, because
`controlCost < ∞` (line 92) is E∫ m v². So the junk value appears only on a P-null set and does not affect the outer
integral.

**3. `controlPayoff`: outer integral over ω (Bochner). Severity: harmless junk (never reached), but a prover must
discharge a nontrivial measurability side condition.**
Evidence: lines 87-88. The integrand f(B_1 + ∫ m v) is bounded by ‖f‖, so it is integrable iff it is
`AEStronglyMeasurable` for the Borel σ-algebra (line 14). `Progressive` (lines 75-79) gives joint measurability for
Borel(Time) ⊗ `usualBrownianSigma P 1`. That σ-algebra is **not** ≤ `borel BrownianPath`: `nullSigma` (lines 66-67)
contains every set of outer measure 0, including non-Borel ones. It is, however, contained in the P-null-measurable
sets. Each `comap (brownianEval r)` is ≤ Borel, outer-null sets are null-measurable, null-measurable sets form a
σ-algebra, and the ⨅ over s > t is below any of its members. So ω ↦ ∫ m v is null-measurable, hence AE-measurable,
and the junk 0 is never reached.

This matters for correctness. Had the junk been reachable, a junk payoff of 0 could exceed the true supremum, for
example f ≡ −1 gives V = −1. The `toReal` of the cost (line 88) is exact, because the cost is required to be `< ∞`
(line 92). `controlCost` (lines 81-83) is a `lintegral` with no junk. `ofReal` never clamps because m ≥ 0. Its
ω-integrand is null-measurable as well, so the lower `lintegral` equals the true expectation (`lintegral_congr_ae`
needs no measurability).

Splitting E[f − ½∫ m v²] into E f − ½ E∫ m v² is legitimate because both terms are finite. So it equals the paper's
expectation (excerpts l.42-44).

**4. `controlValue`: `sSup` on ℝ. Severity: harmless junk (never reached).**
Evidence: lines 90-92. The set is nonempty: v ≡ 0 is `Progressive` (it is constant), has cost 0, and has payoff
E f(B_1). It is bounded above by ‖f‖ for every v, junk or not: payoff ≤ ∫ f(...) ≤ ‖f‖, because the subtracted cost
is ≥ 0 and a junk integral of 0 is also ≤ ‖f‖. So `Real.sSup` (junk 0 on an empty or unbounded set, Real/Basic.lean:168,
183) is the true supremum, and |V| ≤ ‖f‖ as in the paper (l.49).
- Could junk push `controlValue` above the paper's V_f(m)? Only through the outer Bochner integral, which finding 3
  rules out.
- Is the control class the paper's? Yes: progressively measurable real processes on [0,1] with finite E∫ m v².

**5. `variationalValue`: EReal arithmetic. Severity: harmless (correct encoding).**
Evidence: line 95, `((α * controlValue … : ℝ) : EReal) + (entropy m).toEReal`.
- real + ⊤ = ⊤ (`EReal.coe_add_top`), and `ENNReal.toEReal ⊤ = ⊤` (`EReal.coe_ennreal_top`). So "trials of infinite
  entropy have value +∞" holds literally (excerpts l.60). There is no ⊥ + ⊤ case, because the first summand is real.
- The infimum is over the type `Trial`, which is nonempty. m ≡ 1 gives D = 1 − t and a pointwise integrand of 0,
  including `⊤ − ⊤ = 0` at t = 1, so S = 0 and the value is α V(1) < ⊤.
- Every value is ≥ −α‖βφ‖, so the infimum is a real number. The statement's `∃ p : ℝ, variationalValue = p`
  (line 100) is a genuine claim, consistent with the paper (the limit of real numbers E p_N, l.54-55).

**6. `Trial` against the paper's 𝒰. Severity: none (exact match).**
Evidence: lines 46-51. A `Trial` is a monotone function [0,1] → [0,1] that is measurable for the subtype σ-algebra,
i.e. Borel. It is the paper's 𝒰 (l.34). Measurability is redundant given monotonicity, but harmless. The
"no condition that m = 1 near 1" clause is respected. An m that vanishes on [a,1] gets S = ⊤ (finding 1), which is
the right value.

**7. `pressure`, `sphereLaw` and `patternCount`, with the shift N + 1. Severity: harmless (junk avoided by the shift).**
Evidence: lines 19-44 and 101-104.
- `sphereLaw (N+1)`: `toSphere univ = dim · vol(ball 0 1)` (HaarToSphere.lean:87) is finite and nonzero for
  dim = N + 1 ≥ 1. So `unitSphereLaw` is a probability measure.
- In the theorem, `Real.sqrt (N+1) ≠ 0` and the division by N + 1 is real division by a nonzero number.
- The integrand exp(βH) is continuous and lies in [e^{−βM‖φ‖}, e^{βM‖φ‖}]. So the integral is a genuine positive
  number and `Real.log` is never applied to 0.
- `pressure` is continuous in g and bounded by (M/N)β‖φ‖. Hence `expectedPressure` is a genuine Bochner integral and
  `{g | ε < |…|}` is measurable.
- `patternCount = ⌊α N⌋₊` equals ⌊αN⌋ because αN ≥ 0. When it is 0, H = 0 and p = 0, which is correct.
- `patternLaw` makes all M × N coordinates i.i.d. N(0,1), i.e. M independent standard Gaussian vectors (l.23).
- The shift N ↦ N + 1 only avoids the paper's undefined p_0 (`Filter.tendsto_add_atTop_iff_nat`).
- The strict `ε < |…|` (line 104) is equivalent, over all ε > 0, to the paper's convergence in probability, using
  {≥ ε} ⊆ {> ε/2}.

The only definitional trust point is that the normalized cone measure `toSphere` equals the uniform (rotation-invariant)
probability on the sphere. This is standard for Lebesgue measure. Mathlib at the pin has `toSphere` but no lemma
identifying it with normalized surface measure. Severity: harmless.

**8. Filtration and progressive measurability. Severity: harmless (modelling choice, matching the standard meaning of
"usual filtration").**
Evidence: lines 64-79.
- `usualBrownianSigma P t = ⨅_{s>t} (σ(B_r : r ≤ s) ⊔ σ(N))`, where N is every P-outer-null set, i.e. all subsets of
  Borel null sets. This is exactly the usual augmentation (right-continuous, complete) of the natural filtration of
  the coordinate process. The form ⋂_{s>t}(F⁰_s ∨ N) equals (⋂_{s>t}F⁰_s) ∨ N, a standard fact, and for Brownian
  motion it also equals F⁰_t ∨ N (Blumenthal).
- Right continuity holds by construction: ⋂_{u>t}⋂_{s>u} = ⋂_{s>t}.
- At t = 1 the σ-algebra includes germ information from just after time 1. That is standard for right-continuous
  filtrations and adds nothing for Brownian motion, again by Blumenthal.
- `Progressive` is Mathlib's `IsProgressive` written out by hand (Adapted.lean:192). It uses the product of
  Borel(Iic t) with F_t, for each t ∈ Time. It could not use `IsProgressive`, because the augmented σ-algebras are
  not ≤ the Borel ambient σ-algebra, which `Filtration` requires (Filtration.lean:54).
- Mismatch of time indices: controls and the filtration are indexed by `Time = [0,1]`, and only the generators use
  ℝ≥0. Since the problem lives on [0,1], this is faithful.
- Canonical space: the paper's B is "standard Brownian motion with its usual filtration" on an unspecified space.
  `hB : IsBrownianReal brownianEval P` on C(ℝ≥0,ℝ) with the Borel σ-algebra determines P uniquely as Wiener measure,
  because Borel = cylinder σ-algebra on this Polish space. With B's own augmented filtration, V_f(m) depends only on
  the law of B, so fixing the canonical space loses nothing.
- Satisfiability: Mathlib at the pin cannot construct such a P. Wiener measure exists mathematically, so the
  hypotheses are not contradictory and the theorem is not vacuous. A prover cannot refute `hB`.

**9. Quantifier structure. Severity: none.**
Evidence: lines 97-104. The order is ∀ P (probability, Brownian), ∀ α > 0, β > 0, φ ∈ C_b, ∃ p : ℝ such that
- 𝒫 = p,
- E p_{N+1} → p, and
- ∀ ε > 0, P_{N+1}(|p_{N+1} − p| > ε) → 0.

f = βφ is `β • φ` (line 95). This is the paper's statement. Convergence in probability through the marginal laws is
the standard meaning for a deterministic limit. Nothing is assumed that the theorem asserts.

**Considered and rejected as problems:**
- Weaker or easier forms of the conclusion: none found.
- A junk value that would let 𝒫 be computed trivially: none found. Every junk branch is either unreachable
  (findings 3, 4, 7) or confined to a null set (findings 1, 2).
- The trial class and the control class are neither larger nor smaller than the paper's.

---

## Per-reader differences from the frozen statement

All three readings compile. Each asserts that 𝒫 is real (`∃ … : ℝ, … = ↑…`), uses EReal for the infimum, and avoids
ENNReal truncation in the same way as the frozen file. The cells marked "same" are routine to bridge (lemma L0 below).

| Aspect | Frozen | A | B | C |
|---|---|---|---|---|
| Probability space | canonical C(ℝ≥0,ℝ), Borel, P with `IsBrownianReal` (so P is Wiener measure) | ∀ Ω : Type, P, B with `IsBrownianReal B P` + `∀ t, Measurable (B t)` (A l.140-142) | ∀ `BMSetup` (B l.40-54): complete space, every path continuous, B₀ ≡ 0, Gaussian increments independent of F_s | ∀ Ω, P, F, B with `IsBrownianReal` + adapted + increments independent of F_s (C l.86-91) |
| Filtration | usual augmentation of the natural filtration (not ≤ Borel) | **natural, unaugmented, not right-continuous** (`Filtration.natural`, A l.98-99) | **any** complete right-continuous F making B an F-BM (contains the augmentation) | **any** F ≤ mΩ making B an F-BM (no completeness or right continuity required) |
| Control class | `Progressive` for the augmentation, v : Time → Ω → ℝ | `IsProgressive`, v : ℝ≥0 → Ω → ℝ | `IsStronglyProgressive` (same as measurable for ℝ) | `IsStronglyProgressive` |
| Cost | ∫⁻ ω ∫⁻ t∈[0,1] ofReal(m v²) | same, over Icc 0 1 on ℝ | same | same |
| Payoff | E f(…) − (cost).toReal/2 (split) | one Bochner integral E[f(…) − ½∫ m v²], interval integrals | same as A, set integral on Icc | same as A |
| sup | `Real.sSup` (true supremum, finding 4) | EReal ⨆ | EReal ⨆ over subtype | `Real.sSup` (true supremum, same argument) |
| 𝒰 | `Trial` on Time | ℝ → ℝ, measurable, MonotoneOn/values on [0,1] | same as A | same as A |
| S(m) | ∫⁻ over Time of (ofReal D)⁻¹ − (ofReal(1−t))⁻¹, then /2 | `if D=0 then ⊤ else ofReal(1/D − 1/(1−t))` on Ico 0 1 | 1/ofReal D − 1/ofReal(1−t) on Ico 0 1 | ofReal⁻¹ − ofReal⁻¹ on Ioo 0 1 |
| +∞ / inf | EReal, real + ⊤ = ⊤ | EReal, (α:EReal)·V + S | same as A | EReal `sInf` of the image |
| σ_N | normalized `toSphere`, pushed forward by √N | same, plus a harmless restriction to S_N | `cond toSphere univ` on the unit sphere, with √N inside the integrand | normalization applied after the push-forward (equal) |
| Patterns | pi of pi of `gaussianReal 0 1` | identical | pi of `stdGaussian (E N)`, inner product | an arbitrary array (Ξ, Q, G), `iIndepFun`, each law `stdGaussian` |
| φ | `ℝ →ᵇ ℝ` | `ℝ →ᵇ ℝ` | φ : ℝ → ℝ with `Continuous` + bound hypotheses | `ℝ →ᵇ ℝ` |
| Index N, convergence in probability | N + 1, `ε < |…|` | N from 0 (p₀ = 0 is junk), `ε ≤` | same as A | N from 0, `TendstoInMeasure` (`ε ≤ edist`) |

Reading-side observations (severity: reading-side only):
- **C**'s comment (C l.15-17, 198-200) says "the value of V depends on F in general". Under standard theory this is
  not so: V_F is the same for every F under which B is an F-BM (lemma L3). C's ∀F statement is therefore not
  stronger than the paper in truth value, though it looks stronger.
- **B**'s `start : ∀ ω, B 0 ω = 0` and `cts : ∀ ω` mean the frozen canonical space (not every path starts at 0, and
  it is not complete) is **not** directly an instance of B's setup. Instantiating it needs restriction to {ω₀ = 0}
  and completion (lemma L4).
- **A**'s hypothesis `Ω : Type` and **B**'s fixed universe `Type` cover the frozen canonical space. C is
  universe-polymorphic.

## Closure plan (lemmas, direction, difficulty, availability at the pin)

- **L0: definitional bridges. Routine; every ingredient is in Mathlib.**
  - 𝒰 against `Trial`: restrict, or extend by `m ∘ Set.projIcc 0 1`, which is monotone and measurable.
  - Entropy pointwise for t < 1: `ENNReal.ofReal_inv_of_pos`, `ENNReal.ofReal_sub`.
  - Integrals on Time against ℝ (`integral_subtype_comap`).
  - EReal ⨆ against `Real.sSup` on a nonempty set bounded above.
  - Split of the payoff (`integral_sub`, `integral_toReal`).
  - Index shift (`Filter.tendsto_add_atTop_iff_nat`); `ε <` against `ε ≤`.
  - σ_N: `Measure.map_smul`, `integral_map`, `Measure.restrict_eq_self_of_ae_mem`.
  - Gaussian patterns: `stdGaussian_eq_map_pi_orthonormalBasis` with `EuclideanSpace.basisFun` and
    `EuclideanSpace.measurableEquiv`.
  - For C: `iIndepFun_iff_map_fun_eq_pi_map` + `integral_map`. Existence of a joint array for all N via
    `Measure.infinitePi`.
- **L1: augmentation invariance.** On the canonical space, V with the natural filtration F⁰ equals V with the usual
  augmentation.
  - Easy direction (≤): F⁰_t ≤ `usualBrownianSigma P t`, so the class of controls only grows.
  - Hard direction (≥) needs two things. (a) F⁰_{t+} ⊆ F⁰_t ∨ N (Blumenthal or simple Markov). Mathlib has the weak
    Markov property `indepFun_shift` but not this. (b) A "progressive version" lemma: every (F⁰ ∨ N)-progressive
    process is λ⊗P-a.e. equal to an F⁰-progressive one. This is absent from Mathlib.
  - No stochastic integration is needed. Difficulty: medium to hard.
- **L2: law transfer.** For any (Ω, P, B) with `IsBrownianReal` and B's natural filtration, V equals the canonical
  value.
  - Ingredients: Doob-Dynkin on Iic t × Ω (`Measurable.exists_eq_measurable_comp`, present); a continuous
    modification on a full-measure set; uniqueness of Wiener measure from its fdd (π-system uniqueness is present;
    Borel = cylinder σ-algebra on C(ℝ≥0,ℝ) is not stated in Mathlib).
  - Modifying B on a null set changes the natural filtration by null sets, so L2 also uses L1-type arguments.
  - Difficulty: medium.
- **L3: filtration-enlargement invariance.** For every filtration F under which B is an F-BM, V_F = V_{F^B}.
  - Easy direction (≥): F contains F^B (adaptedness), and for B's setup it also contains the augmentation
    (completeness and right continuity).
  - Hard direction (≤) needs one of two arguments. (i) A verification theorem: Itô's formula for Φ solving
    ∂ₜΦ + ½Φₓₓ + ½ m Φₓ² = 0 with Φ(1,·) = f, plus approximation of f ∈ C_b and m ∈ 𝒰. (ii) Girsanov combined with the
    Gibbs/Donsker-Varadhan variational principle.
  - Neither is available: Mathlib at the pin has no stochastic integral, Itô formula or Girsanov theorem.
    Difficulty: hard (out of reach at the pin).
- **L4: instantiation bridge.** Realize the frozen setup as a B- or C-setup: complete the canonical σ-algebra
  (`Measure.completion`, present), restrict to {ω₀ = 0} for B, and take F = `usualBrownianSigma`.
  - Show that B_t − B_s is independent of F_s = ⋂_{u>s}(F⁰_u ∨ N). Use weak Markov at u > s, let u ↓ s using path
    continuity, and note that null sets do not affect independence. The limit step is not a named Mathlib lemma.
  - Show that integrals against the completion agree with those against P.
  - Difficulty: medium.

| Reader | Reader ⇒ frozen | Frozen ⇒ reader | Bottleneck |
|---|---|---|---|
| A | Instantiate A at the canonical space (Ω : Type ok; `hBm` follows from continuity). This gives 𝒫_nat = lim. Trivially 𝒫_nat ≤ 𝒫_frozen; equality needs **L1 (≥)**. Plus L0. | **L1 + L2** + L0 | L1: Blumenthal + progressive version (not in Mathlib; no stochastic calculus needed) |
| B | **L4** (+ L0). After L4 this is the easiest direction of the whole table: no deep probability. | **L3 + L2** + L0 | L3 (stochastic calculus, absent) |
| C | (i) Instantiate at F = natural filtration on the Borel canonical space; independence of increments comes from `indepFun_shift`, which is close to present. Then **L1**. Or (ii) **L4**. Plus L0 (pattern array via `infinitePi`). | **L3 + L2** + L0 | L3 |

Mathematically, under standard Brownian stochastic-control theory, all four statements are equivalent. In Lean at the
pin, the only feasible implication is B ⇒ frozen (through L4) or C ⇒ frozen (through L4). Every implication from the
frozen statement to a reading needs L3 (B, C) or L1 + L2 (A), and those are beyond present Mathlib.
