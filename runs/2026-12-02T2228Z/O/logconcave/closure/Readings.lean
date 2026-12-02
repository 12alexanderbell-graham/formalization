import Mathlib

-- ===== reader A: runs/2026-12-02T2228Z/O/logconcave/A/reading.lean (verbatim apart from the import line) =====

/-!
# Reader A: query complexity of well-conditioned log-concave sampling (O120)

A blind reading of the abstract and of the model, definitions and main theorem of the
introduction. All definitions below are written from the source text. The claims are the
`theorem reading…` statements at the end and are left as `sorry`. The helper lemmas
(quadratic lower bound on a potential of the class, integrability of its Gibbs weight,
positivity of the normalizing constant, the target law being a probability measure) are proved,
so that the target law is a genuine probability measure for every potential in the class.
-/

namespace ReaderA

open MeasureTheory Filter Topology

noncomputable section

/-- The ambient space `ℝ^d`, written as Euclidean space on `Fin d`. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The Hessian of `V` at `x`, written as the second Fréchet derivative: the continuous bilinear
form `(h, k) ↦ D²V(x) h k`. For a `C²` potential this is the true second derivative. -/
def hess {d : ℕ} (V : Rd d → ℝ) (x : Rd d) : Rd d →L[ℝ] Rd d →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ V) x

/-- The class `𝒱_d`: `V ∈ C²(ℝ^d)`, `V(0) = 0`, `∇V(0) = 0`, and `I_d ⪯ ∇²V(x) ⪯ 2 I_d` for every
`x`. The Loewner order between the (symmetric) Hessian and multiples of the identity is written as
the quadratic-form inequalities `‖h‖² ≤ D²V(x) h h ≤ 2 ‖h‖²` for every direction `h`. -/
def InClass (d : ℕ) (V : Rd d → ℝ) : Prop :=
  ContDiff ℝ 2 V ∧ V 0 = 0 ∧ gradient V 0 = 0 ∧
    ∀ x h : Rd d, ‖h‖ ^ 2 ≤ hess V x h h ∧ hess V x h h ≤ 2 * ‖h‖ ^ 2

/-- Taylor: a potential of the class lies above `‖x‖² / 2`. -/
lemma quad_lower {d : ℕ} {V : Rd d → ℝ} (hV : InClass d V) (x : Rd d) :
    ‖x‖ ^ 2 / 2 ≤ V x := by
  obtain ⟨hC, h0, hg, hH⟩ := hV
  have hD0 : fderiv ℝ V 0 = 0 := by
    have : (InnerProductSpace.toDual ℝ (Rd d)).symm (fderiv ℝ V 0) = 0 := hg
    simpa using this
  have hdiff : Differentiable ℝ V := hC.differentiable (by norm_num)
  have hC1 : ContDiff ℝ 1 (fderiv ℝ V) := hC.fderiv_right (by norm_num)
  have hdiff2 : Differentiable ℝ (fderiv ℝ V) := hC1.differentiable (by norm_num)
  set k : ℝ → ℝ := fun t => fderiv ℝ V (t • x) x - t * ‖x‖ ^ 2 with hk
  set g : ℝ → ℝ := fun t => V (t • x) - t ^ 2 / 2 * ‖x‖ ^ 2 with hg'
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s • x) x t := by
    intro t; simpa using (hasDerivAt_id t).smul_const x
  have hgd : ∀ t, HasDerivAt g (k t) t := by
    intro t
    have h1 : HasDerivAt (fun s => V (s • x)) (fderiv ℝ V (t • x) x) t :=
      (hdiff (t • x)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2 * ‖x‖ ^ 2) (t * ‖x‖ ^ 2) t := by
      have := ((hasDerivAt_pow 2 t).div_const 2).mul_const (‖x‖ ^ 2)
      convert this using 1; push_cast; ring
    exact h1.sub h2
  have hkd : ∀ t, HasDerivAt k (hess V (t • x) x x - ‖x‖ ^ 2) t := by
    intro t
    have h1 : HasDerivAt (fun s => fderiv ℝ V (s • x)) (hess V (t • x) x) t :=
      (hdiff2 (t • x)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have h1' : HasDerivAt (fun s => fderiv ℝ V (s • x) x) (hess V (t • x) x x) t := by
      simpa using h1.clm_apply (hasDerivAt_const t x)
    have h2 : HasDerivAt (fun s : ℝ => s * ‖x‖ ^ 2) (‖x‖ ^ 2) t := by
      simpa using (hasDerivAt_id t).mul_const (‖x‖ ^ 2)
    exact h1'.sub h2
  have hkmono : Monotone k := by
    apply monotone_of_deriv_nonneg (fun t => (hkd t).differentiableAt)
    intro t; rw [(hkd t).deriv]; linarith [(hH (t • x) x).1]
  have hk0 : k 0 = 0 := by simp [hk, hD0]
  have hgmono : MonotoneOn g (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun t _ => (hgd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hgd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hgd t).deriv, ← hk0]
      exact hkmono ht.1.le
  have := hgmono (by simp : (0:ℝ) ∈ Set.Icc 0 1) (by simp : (1:ℝ) ∈ Set.Icc 0 1) zero_le_one
  simp [hg', h0] at this
  linarith

/-- The Gibbs weight `e^{-V}` of a potential of the class is Lebesgue integrable
(it is dominated by the Gaussian `e^{-‖x‖²/2}`). -/
lemma integrable_gibbs {d : ℕ} {V : Rd d → ℝ} (hV : InClass d V) :
    Integrable (fun x : Rd d => Real.exp (-V x)) := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Rd d) (b := (1 / 2 : ℂ))
    (by norm_num) 0 0
  have hG : Integrable (fun x : Rd d => Real.exp (-(1 / 2) * ‖x‖ ^ 2)) := by
    refine hc.norm.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [zero_mul, add_zero, Complex.norm_exp]
    congr 1
    simp [Complex.mul_re]
    norm_cast
  refine hG.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (Real.continuous_exp.comp (hV.1.continuous.neg)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    linarith [quad_lower hV x]

/-- The normalizing constant `Z_V = ∫ e^{-V(x)} dx` (a genuine Bochner integral for `V` in the
class, by `integrable_gibbs`). -/
def Z {d : ℕ} (V : Rd d → ℝ) : ℝ := ∫ x, Real.exp (-V x)

lemma Z_pos {d : ℕ} {V : Rd d → ℝ} (hV : InClass d V) : 0 < Z V :=
  integral_exp_pos (integrable_gibbs hV)

/-- The target law `π_V(dx) = Z_V⁻¹ e^{-V(x)} dx`. -/
def targetLaw {d : ℕ} (V : Rd d → ℝ) : Measure (Rd d) :=
  volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x) / Z V))

lemma targetLaw_isProb {d : ℕ} {V : Rd d → ℝ} (hV : InClass d V) :
    IsProbabilityMeasure (targetLaw V) := by
  constructor
  rw [targetLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_div]
    change ENNReal.ofReal (Z V / Z V) = 1
    rw [div_self (Z_pos hV).ne', ENNReal.ofReal_one]
  · exact (integrable_gibbs hV).div_const _
  · exact Filter.Eventually.of_forall fun x => div_nonneg (Real.exp_pos _).le (Z_pos hV).le

/-- An oracle response: a value in `ℝ` and a gradient in `ℝ^d`. -/
abbrev Resp (d : ℕ) := ℝ × Rd d

/-- The exact first-order oracle: a query at `x` returns `(V(x), ∇V(x))`. -/
def oracle {d : ℕ} (V : Rd d → ℝ) (x : Rd d) : Resp d := (V x, gradient V x)

/-- A randomized adaptive first-order algorithm in dimension `d` with query budget `q`, using
random seeds `ω` from a measurable space `Ω` (the probability law of the seed is supplied
separately). The `k`-th query point is a measurable function of the seed and of the `k` responses
received so far; the output is a measurable function of the seed and of the `q` responses.
Nothing in the structure refers to the potential: the algorithm's only information about `V` is
the list of oracle responses. Query maps with index `k ≥ q` are never used. -/
structure Algorithm (d q : ℕ) (Ω : Type) [MeasurableSpace Ω] where
  query : (k : ℕ) → Ω → (Fin k → Resp d) → Rd d
  query_meas : ∀ k, Measurable (fun p : Ω × (Fin k → Resp d) => query k p.1 p.2)
  output : Ω → (Fin q → Resp d) → Rd d
  output_meas : Measurable (fun p : Ω × (Fin q → Resp d) => output p.1 p.2)

/-- The responses received during the first `k` queries of the execution of `A` on `V` with
seed `ω`. -/
def Algorithm.history {d q : ℕ} {Ω : Type} [MeasurableSpace Ω] (A : Algorithm d q Ω)
    (V : Rd d → ℝ) (ω : Ω) : (k : ℕ) → (Fin k → Resp d)
  | 0 => Fin.elim0
  | k + 1 =>
      Fin.snoc (α := fun _ => Resp d) (A.history V ω k)
        (oracle V (A.query k ω (A.history V ω k)))

/-- The output `X` of the execution of `A` on `V` with seed `ω`: exactly `q` oracle calls. -/
def Algorithm.run {d q : ℕ} {Ω : Type} [MeasurableSpace Ω] (A : Algorithm d q Ω)
    (V : Rd d → ℝ) (ω : Ω) : Rd d :=
  A.output ω (A.history V ω q)

/-- `‖𝓛(X) − π_V‖_TV ≤ r`, with `‖μ − η‖_TV = sup_B |μ(B) − η(B)|` over measurable `B`: the
supremum is at most `r` iff every term is. The law of `X` is evaluated as `P(X ∈ B)`. -/
def TVWithin {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Rd d)
    (π : Measure (Rd d)) (r : ℝ) : Prop :=
  ∀ B : Set (Rd d), MeasurableSet B → |(P (X ⁻¹' B)).toReal - (π B).toReal| ≤ r

/-- Budget `q` suffices in dimension `d`: some algorithm (on some probability space of seeds)
making `q` queries on every execution returns `X` with `‖𝓛(X) − π_V‖_TV ≤ 1/10` for every `V`
in the class. -/
def Achievable (d q : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
    ∃ A : Algorithm d q Ω, ∀ V : Rd d → ℝ, InClass d V → TVWithin P (A.run V) (targetLaw V) (1 / 10)

/-- `Q` is the smallest admissible budget in dimension `d`. -/
def IsQ (d Q : ℕ) : Prop := IsLeast {q : ℕ | Achievable d q} Q

/-- `γ` belongs to the set `{γ ≥ 0 : Q(d) ≤ d^{γ+o(1)}}`: there is `e(d) → 0` with
`Q(d) ≤ d^{γ + e(d)}` for all large `d` (i.e. some admissible budget is at most that). -/
def GoodExponent (γ : ℝ) : Prop :=
  0 ≤ γ ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ d in atTop, ∃ q : ℕ, Achievable d q ∧ (q : ℝ) ≤ (d : ℝ) ^ (γ + e d)

/-- Upper bound: for every `ε > 0` there is `C_ε < ∞` with `Q(d) ≤ C_ε d^ε` for all `d ≥ 2`. -/
theorem readingUpperBound :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ d : ℕ, 2 ≤ d →
      ∃ q : ℕ, Achievable d q ∧ (q : ℝ) ≤ C * (d : ℝ) ^ ε := sorry

/-- Lower bound: absolute constants `c > 0` and `d₀` with `Q(d) ≥ c log d` for `d ≥ d₀`
(every admissible budget is at least `c log d`; if none exists the bound holds trivially). -/
theorem readingLowerBound :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → 2 ≤ d →
      ∀ q : ℕ, Achievable d q → c * Real.log d ≤ q := sorry

/-- "The lower bound applies to arbitrary randomized adaptive first-order algorithms": the lower
bound with `Achievable` unfolded, quantifying over every seed space, every seed law, and every
measurable adaptive algorithm. It is the same statement as `readingLowerBound`. -/
theorem readingLowerBoundAllAlgorithms :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → 2 ≤ d →
      ∀ (q : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
        ∀ A : Algorithm d q Ω,
          (∀ V : Rd d → ℝ, InClass d V → TVWithin P (A.run V) (targetLaw V) (1 / 10)) →
            c * Real.log d ≤ q := sorry

/-- `γ_* = 0`, infimum form: `0` is the greatest lower bound of `{γ ≥ 0 : Q(d) ≤ d^{γ+o(1)}}`. -/
theorem readingGammaInf : IsGLB {γ : ℝ | GoodExponent γ} 0 := sorry

/-- `γ_* = 0`, limsup form: `Q(d)` exists for `d ≥ 2`, and
`limsup_{d → ∞} log Q(d) / log d = 0`, the limsup taken in the extended reals with
`log 0 = −∞` written explicitly. -/
theorem readingGammaLimsup :
    ∃ Q : ℕ → ℕ, (∀ d : ℕ, 2 ≤ d → IsQ d (Q d)) ∧
      Filter.limsup (fun d : ℕ =>
        if Q d = 0 then (⊥ : EReal) else ((Real.log (Q d) / Real.log d : ℝ) : EReal)) atTop = 0 :=
  sorry

end

end ReaderA

/-
Ambiguities and choices (Reader A).

* Space and Hessian. `ℝ^d` is `EuclideanSpace ℝ (Fin d)`. `C²` is `ContDiff ℝ 2`. The Hessian is
  `fderiv ℝ (fderiv ℝ V) x`, a continuous bilinear form; since `V` is `C²` this is the genuine
  second derivative (no junk zero from `fderiv`). `∇V(0) = 0` is Mathlib's `gradient V 0 = 0`
  (the Riesz representative of `fderiv ℝ V 0`, a genuine derivative since `V` is differentiable).
  The Loewner order `I ⪯ ∇²V(x) ⪯ 2I` is read as `‖h‖² ≤ D²V(x)(h,h) ≤ 2‖h‖²` for all `h`; for a
  symmetric operator (the Hessian of a `C²` function is symmetric) this is exactly the Loewner
  order.

* Normalizing constant. `Z_V` is the Bochner integral of `e^{-V}`. It is not a junk value: the
  lemma `quad_lower` proves `V(x) ≥ ‖x‖²/2` from `V(0) = 0`, `∇V(0) = 0`, `∇²V ⪰ I` (Taylor along
  the segment), so `e^{-V}` is dominated by a Gaussian and is integrable (`integrable_gibbs`), and
  `Z_V > 0` because the integrand is positive (`Z_pos`). The target law is
  `volume.withDensity (e^{-V}/Z_V)`, proved to be a probability measure for `V` in the class
  (`targetLaw_isProb`), so `toReal` of its values is never the junk value of `⊤`. Nothing
  about `Z_V` is assumed.

* Algorithm model. A randomized algorithm is: a probability space of seeds `(Ω, P)` (any
  measurable space in `Type` with any probability measure; this covers "random real variables may
  be generated", and by a countable-generation argument it is no more powerful than a seed in
  `[0,1]`), query maps `query k : Ω × (responses so far) → ℝ^d`, and an output map
  `output : Ω × (all q responses) → ℝ^d`, all jointly measurable ("all algorithms are measurable").
  Past query points are not passed as inputs because they are recomputable from the seed and past
  responses (computation between queries is unrestricted, so any function is allowed provided it
  is measurable). Adaptivity: the `k`-th query depends on the earlier responses. "Only information
  about V is through the oracle responses": the maps never receive `V`; the only place `V` enters
  is `oracle V` inside `Algorithm.history`. "An algorithm may depend on d": the algorithm is
  chosen after `d` (inside `Achievable d q`).

* "At most q queries on every execution". The budget `q` is part of the type `Algorithm d q Ω`:
  every execution (every seed, every `V`) makes exactly `q` oracle calls, so the bound holds
  deterministically, not merely in expectation. Algorithms whose number of queries is random
  but always at most `q` are captured by padding: once such an algorithm would stop, it makes
  dummy queries (say at `0`) whose answers its output map ignores. Conversely an exactly-`q`
  algorithm makes at most `q` queries. So the admissible budgets are the same as with explicit
  stopping, and `Achievable d` is upward closed in `q` by the same padding.

* Law and TV distance. `‖𝓛(X) − π_V‖_TV ≤ 1/10` is written as
  `|P(X ∈ B) − π_V(B)| ≤ 1/10` for every measurable `B` (the supremum is at most `1/10` iff each
  term is). `P(X ∈ B)` is `P (X ⁻¹' B)` rather than `(P.map X) B`, so a non-measurable `X` could
  not silently produce the zero measure; in fact `X` is measurable because `V` and `∇V` are
  continuous and all algorithm maps are measurable. All quantities are finite measures of sets,
  so `toReal` is faithful.

* `Q(d)` as the smallest integer. Rather than a number defined with `Nat.find`/`sInf` (which
  would need a junk value when no budget works), `Q(d)` enters only through `Achievable d q`:
  "Q(d) ≤ N" is "some admissible `q` is `≤ N`" and "Q(d) ≥ M" is "every admissible `q` is
  `≥ M`" (true vacuously if no `q` works, matching `Q(d) = ∞`). `IsQ d Q` (`IsLeast`) names
  the smallest budget where a number is needed (limsup form), and there its existence is
  asserted, not assumed.

* Upper bound: `∀ ε > 0, ∃ C, ∀ d ≥ 2, Q(d) ≤ C d^ε`; `d^ε` is `Real.rpow` with base `≥ 2`.
* Lower bound: `∃ c > 0, ∃ d₀, ∀ d ≥ d₀` (and `d ≥ 2`, the setting of the paper; enlarging `d₀`
  is harmless), `Q(d) ≥ c log d`; `Real.log d` has argument `≥ 2`, so no junk.
* "The lower bound applies to arbitrary randomized adaptive first-order algorithms": I read
  nothing beyond the lower bound itself (the quantification over all algorithms is already in
  `Achievable`); `readingLowerBoundAllAlgorithms` only unfolds it.
* `γ_*`, infimum form: `d^{γ+o(1)}` is read as `d^{γ + e(d)}` for some sequence `e(d) → 0`, for
  all large `d`. Instead of `sInf` (junk `0` on the empty set) I state `IsGLB … 0`.
* `γ_*`, limsup form: the limsup is taken in `EReal` (a complete lattice, so no junk for an
  unbounded sequence), the sequence `log Q(d)/log d` is formed with `Q(d)` the least admissible
  budget (asserted to exist for `d ≥ 2`), and `log 0` is written as `⊥ = −∞` explicitly instead
  of Lean's junk `Real.log 0 = 0`. Values of `Q` for `d < 2` do not affect the limsup.
* The accuracy `1/10` is fixed as in the text; the constant `C_ε` may depend on `ε` only.
-/

-- ===== reader B: runs/2026-12-02T2228Z/O/logconcave/B/reading.lean (verbatim apart from the import line) =====

/-!
Reader B, family logconcave: Subpolynomial query complexity for well-conditioned log-concave sampling.
-/

open MeasureTheory Filter Topology

namespace ReaderB

/-- The space `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Class `𝒱_d`: `C²` potentials with `V 0 = 0`, `∇V 0 = 0` and `I ⪯ ∇²V(x) ⪯ 2I` everywhere.
The Hessian at `x` is the bilinear form `fderiv ℝ (fderiv ℝ V) x : E →L E →L ℝ`, and the Loewner order
is written as `‖v‖² ≤ ∇²V(x)(v,v) ≤ 2‖v‖²` for all `v`. -/
def IsClassV (d : ℕ) (V : E d → ℝ) : Prop :=
  ContDiff ℝ 2 V ∧ V 0 = 0 ∧ gradient V 0 = 0 ∧
    ∀ x v : E d, ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v ∧ fderiv ℝ (fderiv ℝ V) x v v ≤ 2 * ‖v‖ ^ 2

/-- The unnormalised partition function `Z_V = ∫ e^{-V}` as an extended-real lintegral. -/
noncomputable def Z (d : ℕ) (V : E d → ℝ) : ENNReal :=
  ∫⁻ x : E d, ENNReal.ofReal (Real.exp (-V x))

/-- The target law `π_V = Z_V⁻¹ e^{-V} dx` (a measure; `Z_V⁻¹` is an `ENNReal` inverse). -/
noncomputable def piV (d : ℕ) (V : E d → ℝ) : Measure (E d) :=
  (Z d V)⁻¹ • (volume : Measure (E d)).withDensity (fun x => ENNReal.ofReal (Real.exp (-V x)))

/-- `Z_V` is finite and positive for `V ∈ 𝒱_d` (so the `ENNReal` inverse is the honest one). -/
theorem readingPartitionFinitePos (d : ℕ) (V : E d → ℝ) (hV : IsClassV d V) :
    0 < Z d V ∧ Z d V < ⊤ := sorry

/-- A response of the exact first-order oracle at `x`: `(V x, ∇V x)`. -/
noncomputable def oracle {d : ℕ} (V : E d → ℝ) (x : E d) : ℝ × E d := (V x, gradient V x)

/-- A randomized adaptive algorithm in dimension `d`: a probability space of random seeds `Ω`,
query maps `query n : Ω → history → point` for each round `n`, and an output map. A history is a
sequence `ℕ → ℝ × E d` of oracle responses (entries not yet obtained are the default `(0,0)`).
All maps are jointly measurable. Computation between queries is unrestricted (arbitrary
measurable functions); the algorithm never sees `V`, only the history. -/
structure Alg (d : ℕ) where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  P : Measure Ω
  [hP : IsProbabilityMeasure P]
  query : ℕ → Ω → (ℕ → ℝ × E d) → E d
  output : Ω → (ℕ → ℝ × E d) → E d
  query_meas : ∀ n, @Measurable (Ω × (ℕ → ℝ × E d)) (E d) (@Prod.instMeasurableSpace _ _ mΩ _) _
    (fun p => query n p.1 p.2)
  output_meas : @Measurable (Ω × (ℕ → ℝ × E d)) (E d) (@Prod.instMeasurableSpace _ _ mΩ _) _
    (fun p => output p.1 p.2)

attribute [instance] Alg.mΩ Alg.hP

/-- History after `n` rounds on seed `ω` against potential `V`: query `n` sees the history in which
only entries `< n` are filled; the answer is written in position `n`. The only dependence on `V` is
through `oracle V`. -/
noncomputable def Alg.history {d : ℕ} (A : Alg d) (V : E d → ℝ) (ω : A.Ω) : ℕ → (ℕ → ℝ × E d)
  | 0 => fun _ => (0, 0)
  | n + 1 => Function.update (A.history V ω n) n (oracle V (A.query n ω (A.history V ω n)))

/-- The output of the run with at most `q` queries (exactly rounds `0..q-1` are performed, so every
execution makes at most, indeed exactly, `q` queries; making fewer is covered by ignoring answers). -/
noncomputable def Alg.result {d : ℕ} (A : Alg d) (q : ℕ) (V : E d → ℝ) (ω : A.Ω) : E d :=
  A.output ω (A.history V ω q)

/-- The law of the output. -/
noncomputable def Alg.law {d : ℕ} (A : Alg d) (q : ℕ) (V : E d → ℝ) : Measure (E d) :=
  A.P.map (A.result q V)

/-- `‖μ-η‖_TV ≤ δ`, i.e. `sup_B |μ B - η B| ≤ δ` over measurable `B`, written without a `sSup`. -/
def TVLe {α : Type*} [MeasurableSpace α] (μ η : Measure α) (δ : ℝ) : Prop :=
  ∀ B : Set α, MeasurableSet B → |(μ B).toReal - (η B).toReal| ≤ δ

/-- A budget `q` is feasible in dimension `d`: some algorithm making at most `q` queries on every
execution is within TV distance `1/10` of `π_V` for every `V ∈ 𝒱_d`. -/
def Feasible (d q : ℕ) : Prop :=
  ∃ A : Alg d, ∀ V : E d → ℝ, IsClassV d V → TVLe (A.law q V) (piV d V) (1 / 10)

/-- `Q(d) = k` : `k` is the least feasible budget. -/
def IsQ (d k : ℕ) : Prop := IsLeast {q | Feasible d q} k

/-- Upper bound: for each `ε > 0` there is `C_ε` such that for all `d ≥ 2` a feasible budget
at most `C_ε d^ε` exists (hence `Q(d)` exists and is at most that). -/
theorem readingUpper : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ d : ℕ, 2 ≤ d →
    ∃ q : ℕ, Feasible d q ∧ (q : ℝ) ≤ C * (d : ℝ) ^ ε := sorry

/-- Lower bound: absolute `c > 0`, `d₀`, with every feasible budget `≥ c log d` for `d ≥ d₀`. -/
theorem readingLower : ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ q : ℕ,
    Feasible d q → c * Real.log d ≤ q := sorry

/-- "The lower bound applies to arbitrary randomized adaptive first-order algorithms": for every
algorithm `A` in the model (any seed space, adaptive, measurable) that is accurate for all `V ∈ 𝒱_d`
with `q` queries, `c log d ≤ q`. -/
theorem readingLowerArbitrary : ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ q : ℕ,
    ∀ A : Alg d, (∀ V : E d → ℝ, IsClassV d V → TVLe (A.law q V) (piV d V) (1 / 10)) →
      c * Real.log d ≤ q := sorry

/-- `γ_* = 0`, infimum form: `Q(d)` exists for `d ≥ 2`, and `0` is the greatest lower bound of the
set of `γ ≥ 0` with `Q(d) ≤ d^{γ+o(1)}`, i.e. `∀ δ>0, ∃ d₀, ∀ d ≥ d₀, Q(d) ≤ d^{γ+δ}`.
(`IsGLB` instead of `sInf` so an empty set cannot give a junk `0`; the set is nonempty by upper bound.) -/
theorem readingGammaInf : ∃ Q : ℕ → ℕ, (∀ d, 2 ≤ d → IsQ d (Q d)) ∧
    IsGLB {γ : ℝ | 0 ≤ γ ∧ ∀ δ : ℝ, 0 < δ → ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      (Q d : ℝ) ≤ (d : ℝ) ^ (γ + δ)} 0 := sorry

/-- `γ_* = 0`, limsup form: `limsup log Q(d) / log d = 0`; the extra conjuncts (`Q(d) ≥ 1` eventually,
bounded) say the real `limsup` is of a bounded, eventually nonnegative sequence, so it is not junk. -/
theorem readingGammaLimsup : ∃ Q : ℕ → ℕ, (∀ d, 2 ≤ d → IsQ d (Q d)) ∧
    (∀ᶠ d in atTop, 1 ≤ Q d) ∧
    IsBoundedUnder (· ≤ ·) atTop (fun d : ℕ => Real.log (Q d) / Real.log d) ∧
    limsup (fun d : ℕ => Real.log (Q d) / Real.log d) atTop = 0 := sorry

/-!
Ambiguities and choices.
* Hessian: `fderiv ℝ (fderiv ℝ V) x` applied to `v v`; for `C²` `V` it is the true Hessian, no junk.
  Loewner order: `‖v‖² ≤ H(v,v) ≤ 2‖v‖²` for every `v`. Gradient: Mathlib `gradient` (differentiable).
* `Z_V`: positive (exp > 0, Lebesgue nonzero) and finite (`V(x) ≥ ‖x‖²/2` from strong convexity and
  `∇V(0)=0`, `V 0 = 0`); stated as `readingPartitionFinitePos`, so `Z⁻¹` in `ENNReal` is honest.
  `π_V` is a measure; it is a probability measure by that lemma.
* Algorithm: fixed seed space in `Type` (universe 0 only; harmless since `[0,1]^ℕ` is universal).
  Queries `query n ω h` measurable in `(ω, h)`; history padded with `(0,0)` beyond filled entries, so
  query `n` can only use answers `< n` plus the seed. Output measurable. Oracle information only via
  `Alg.history`, which touches `V` only through `oracle V`. The algorithm is built before `V` (`∃ A, ∀ V`).
  "At most `q` queries on every execution" is by construction: `result q` runs exactly rounds `< q`
  for every seed; an algorithm making fewer simulates by ignoring answers. No expectation budget.
* TV: stated as `∀ B measurable, |μ B - η B| ≤ δ` (equivalent to `sup ≤ δ`), via `toReal` of finite
  measures (the law is a probability measure when maps are measurable, which they are for `V ∈ 𝒱_d`
  since `V` and `∇V` are continuous; `Measure.map` junk `0` otherwise does not arise).
* `Q(d)`: not a `sInf`; `IsQ d k` says `k` is the least feasible budget (no value if none works).
  Upper bound is phrased with existence of a feasible `q ≤ C d^ε`. The lower bound says every
  feasible `q` is `≥ c log d` (vacuous if none, consistent with `Q = ∞`).
* `readingLowerArbitrary` is the same content as `readingLower` since `Alg` is already arbitrary.
* `γ_*`: both forms use a chosen `Q` realising `IsQ` for all `d ≥ 2`; `Real.log` is only applied to
  `Q d ≥ 1` and `d ≥ 2` eventually (the extra conjuncts); `d^(γ+δ)` uses `rpow` with base `d ≥ 0`.
-/

end ReaderB

-- ===== reader C: runs/2026-12-02T2228Z/O/logconcave/C/reading.lean (verbatim apart from the import line) =====

/-!
# Reader C, target O, O120: query complexity of well-conditioned log-concave sampling

Written from the excerpt of the source only (abstract, model, theorem and the
introduction's definition of the optimal dimension exponent). Every notion
below is written from that text; Mathlib notions are used only for the
underlying objects (derivatives, measures, the `gradient` operator, `Filter`).
-/

open MeasureTheory Filter Topology

namespace ReaderC

noncomputable section

/-- The ambient space `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-!
Choices (class `𝒱_d`).

* `C²` is `ContDiff ℝ 2 V` (the second Fréchet derivative exists and is continuous).
* The Hessian at `x` is the second Fréchet derivative `iteratedFDeriv ℝ 2 V x`,
  a continuous symmetric bilinear form on `ℝ^d` (symmetry is automatic from
  Schwarz). We identify it with the quadratic form `v ↦ H_x(v, v)`, which
  determines a symmetric bilinear form, so the Loewner order `A ⪯ B` (that is,
  `B - A` positive semidefinite) is `∀ v, A(v,v) ≤ B(v,v)`.
* `I ⪯ ∇²V(x) ⪯ 2I` is `∀ x v, ‖v‖² ≤ H_x(v,v) ≤ 2‖v‖²`.
* `V(0) = 0` and `∇V(0) = 0`, with `∇V` the gradient for the Euclidean inner
  product (`gradient`, which is `(toDual ℝ E).symm (fderiv ℝ V x)`).
-/
def VClass (d : ℕ) : Set (E d → ℝ) :=
  {V | ContDiff ℝ 2 V ∧ V 0 = 0 ∧ gradient V 0 = 0 ∧
    ∀ x v : E d, ‖v‖ ^ 2 ≤ iteratedFDeriv ℝ 2 V x ![v, v] ∧
      iteratedFDeriv ℝ 2 V x ![v, v] ≤ 2 * ‖v‖ ^ 2}

/-!
Oracle. An exact first-order query at `x` returns `(V x, ∇V x)`.
-/
def oracle {d : ℕ} (V : E d → ℝ) (x : E d) : ℝ × E d :=
  (V x, gradient V x)

/-!
Model of algorithms (choices).

* Randomness: a measurable space `S` of seeds with a probability measure `μS`
  (fixed before the run; the algorithm may depend on `d` and on `q`).
* A `q`-query algorithm is given by query maps `query k s r`: the point of the
  `k`-th query (step `k`, `k` from `0`), as a function of the seed `s` and of the
  response vector `r : Fin q → ℝ × E d`. Only the coordinates `r j` with `j < k`
  may be read: this is the causality field `query_causal`, which encodes that the
  query at step `k` depends only on the seed and the earlier oracle responses.
  Steps `k ≥ q` never occur, so their values are irrelevant; they are kept only
  so that `query` is total on `ℕ`.
* The output map `output s r` gives the returned point `X`. It depends only on the
  seed and the oracle responses.
* Measurability: each `query k` and `output` is jointly measurable in
  `(seed, responses)`.
* "At most `q` queries on every execution": the algorithm always makes exactly
  `q` oracle calls (the execution below has the `q` responses for every seed and
  every `V`). An algorithm that uses fewer queries on some executions is the same
  as one that pads with dummy queries, so this loses nothing when computing `Q(d)`
  as a minimum over `q`. This is the reading I adopt.
* "Only through the oracle": `exec` below is the only way `V` enters. `V` is
  accessed only via `oracle V` at the query points, and `output` never sees `V`.
* `exec A V s n` is the response vector after `n` steps. It is defined by
  recursion on `n`: at step `n` the coordinate `n` is set to the oracle response
  at the point `query n s (exec n)`. Coordinates `j ≥ n` are still `(0, 0)`, but
  causality means they are never read at step `n`. So `exec A V s q` is exactly the
  sequence of `q` oracle responses of the execution with seed `s`.
-/
structure Alg (d q : ℕ) (S : Type) [MeasurableSpace S] where
  query : ℕ → S → (Fin q → ℝ × E d) → E d
  output : S → (Fin q → ℝ × E d) → E d
  query_causal : ∀ (k : ℕ) (s : S) (r r' : Fin q → ℝ × E d),
    (∀ j : Fin q, (j : ℕ) < k → r j = r' j) → query k s r = query k s r'
  query_measurable : ∀ k : ℕ,
    Measurable (fun p : S × (Fin q → ℝ × E d) => query k p.1 p.2)
  output_measurable :
    Measurable (fun p : S × (Fin q → ℝ × E d) => output p.1 p.2)

/-- The response vector after `n` steps of the execution with seed `s` for the
potential `V`. Step `n` writes the oracle response at the query point. -/
def exec {d q : ℕ} {S : Type} [MeasurableSpace S] (A : Alg d q S) (V : E d → ℝ)
    (s : S) : ℕ → (Fin q → ℝ × E d)
  | 0 => fun _ => (0, 0)
  | n + 1 => fun j =>
    if (j : ℕ) = n then oracle V (A.query n s (exec A V s n)) else exec A V s n j

/-- The law of the output `X` of the algorithm `A` for potential `V`. The
pushforward is meaningful because `output` is measurable in the seed (this is
part of the `Achievable` predicate below, which is the only place the law is used). -/
def outputLaw {d q : ℕ} {S : Type} [MeasurableSpace S] (μS : Measure S)
    (A : Alg d q S) (V : E d → ℝ) : Measure (E d) :=
  μS.map (fun s => A.output s (exec A V s q))

/-!
Target law (choices).

* `Z_V = ∫ e^{-V}` is taken in `ℝ≥0∞` as the lower integral of
  `ofReal (exp (-V x))`, so no junk value appears: it is `∞` only if the
  integral diverges. For `V ∈ VClass d` it is finite and positive, because
  `V(x) ≥ half of ‖x‖²` (integrate `∇²V ⪰ I` along the segment from `0` to `x`, using
  `V(0) = 0` and `∇V(0) = 0`), so the integrand is at most `exp (minus half of ‖x‖²)`,
  which is integrable; and the integrand is strictly positive everywhere.
* The density is `e^{-V}`, and the target is `π_V = Z_V⁻¹ · (e^{-V} dx)`. The
  scalar `Z_V⁻¹` is finite and positive by the above, so no junk from `⁻¹ ∞`.
-/
def partitionZ {d : ℕ} (V : E d → ℝ) : ENNReal :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (-V x))

def targetLaw {d : ℕ} (V : E d → ℝ) : Measure (E d) :=
  (partitionZ V)⁻¹ • volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x)))

/-!
Total variation. `‖μ - ν‖_TV = sup_B |μ(B) - ν(B)|` over measurable `B`. The
measures we compare are probability measures, so `toReal` is faithful (finite
values). The supremum is over a bounded set (values in `[0, 1]`), and the set of
`B` is nonempty (it contains `∅`). Nested `⨆` over `Prop`-indexed families gives
`0` for non-measurable `B`, which is the least possible value, so it does not
change the supremum.
-/
def tvDist {d : ℕ} (μ ν : Measure (E d)) : ℝ :=
  ⨆ (B : Set (E d)) (_ : MeasurableSet B), |(μ B).toReal - (ν B).toReal|

/-!
Achievability (choices).

`Achievable d q` says: there is a seed space `(S, μS)` (a probability space) and a
`q`-query algorithm `A` such that for every `V ∈ 𝒱_d` the execution gives a
measurable output and the output law is within total variation one tenth of
`π_V`. Measurability of `s ↦ output` is required explicitly, because
`Measure.map` of a non-measurable map is junk (`0`); the requirement is
consistent with the model (it is implied by the measurability of the
query and output maps, by induction over steps), so it adds no restriction.
The algorithm is one fixed object for all `V` (the sup over `V` is inside the
statement, as in the text: "for every `V ∈ 𝒱_d`").
-/
def Achievable (d q : ℕ) : Prop :=
  ∃ (S : Type) (_ : MeasurableSpace S) (μS : Measure S), IsProbabilityMeasure μS ∧
    ∃ A : Alg d q S, ∀ V ∈ VClass d,
      Measurable (fun s => A.output s (exec A V s q)) ∧
      tvDist (outputLaw μS A V) (targetLaw V) ≤ 1 / 10

/-!
`Q(d)` (choices).

The text defines `Q(d)` as the smallest integer `q` for which an algorithm works.
I do not define a value `Q(d)` by `sInf` on `ℕ`, because `sInf ∅ = 0` would be junk.
Instead, `IsQ Qf` says that `Qf d` is the least element of `{q | Achievable d q}`
for each `d ≥ 2`. If no `q` works for some `d`, no such `Qf` exists, and the
theorems below about `Qf` are then vacuous. The statement of the upper bound
(existence of `q`) is therefore strengthened by the requirement of `IsQ`, and
existence of `Qf` is itself a consequence of the upper bound (not proved here).
-/
def IsQ (Qf : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → IsLeast {q : ℕ | Achievable d q} (Qf d)

/-!
Exponent (choices).

* `Q(d) ≤ d^{γ + o(1)}` is read as: there is a function `h : ℕ → ℝ` with
  `h d → 0` such that `Q(d) ≤ d^{γ + h(d)}` for all large `d` (`∀ᶠ d`), since
  the `o(1)` is only meaningful asymptotically.
* `γ_*` infimum form: `γ_* = inf {γ ≥ 0 : ...}`. I write it as `IsGLB {γ | ...} 0`
  (`0` is the greatest lower bound), which says `γ_* = 0` without the junk value
  of `sInf` on `ℝ` (`sInf ∅ = 0`, and an unbounded-below set would also be junk).
  The set is bounded below by `0` by construction.
* `limsup` form: `limsup` as `d` tends to infinity of `log Q(d)` divided by `log d`. The value `Q(d) = 0` would give
  `log 0`, so I use `EReal`, where `logRatio d = ⊥` when `Q(d) < 1` (the
  mathematical value `-∞` of `log 0`). The limsup in `EReal` is then never junk
  (it is `⊤` for unbounded sequences).
-/
def Admissible (Qf : ℕ → ℕ) (γ : ℝ) : Prop :=
  ∃ h : ℕ → ℝ, Tendsto h atTop (𝓝 0) ∧ ∀ᶠ d in atTop, (Qf d : ℝ) ≤ (d : ℝ) ^ (γ + h d)

def logRatio (Qf : ℕ → ℕ) (d : ℕ) : EReal :=
  if 1 ≤ Qf d then ((Real.log (Qf d) / Real.log (d : ℝ) : ℝ) : EReal) else ⊥

/-!
## Theorems (reading)

The claims are stated as in the text and sorry-ed.
-/

/-- Upper bound: for every `ε > 0` there is a finite `C_ε` with `Q(d) ≤ C_ε d^ε`
for all `d ≥ 2`. -/
theorem reading_upper_bound (Qf : ℕ → ℕ) (hQ : IsQ Qf) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ d : ℕ, 2 ≤ d → (Qf d : ℝ) ≤ C * (d : ℝ) ^ ε := sorry

/-- Lower bound: there are `c > 0` and `d₀` with `Q(d) ≥ c log d` for `d ≥ d₀`.
I require `2 ≤ d₀` so that the range is inside the domain `d ≥ 2` of `Q`. -/
theorem reading_lower_bound (Qf : ℕ → ℕ) (hQ : IsQ Qf) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, 2 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → c * Real.log (d : ℝ) ≤ (Qf d : ℝ) := sorry

/-- The sentence "the lower bound applies to arbitrary randomized adaptive
first-order algorithms": every algorithm (not only the minimiser) that makes `q`
queries in the model above and achieves the accuracy has `q ≥ c log d`. This reads
more than the `Q(d)` form only in that it quantifies over all `q` with `Achievable`,
which is equivalent to the `Q(d)` form given `IsQ`. -/
theorem reading_lower_bound_arbitrary :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, 2 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ q : ℕ, Achievable d q →
        c * Real.log (d : ℝ) ≤ (q : ℝ) := sorry

/-- `γ_* = 0`, infimum form: `0` is the greatest lower bound of the admissible
exponents `γ ≥ 0`. -/
theorem reading_gamma_inf_zero (Qf : ℕ → ℕ) (hQ : IsQ Qf) :
    IsGLB {γ : ℝ | 0 ≤ γ ∧ Admissible Qf γ} 0 := sorry

/-- `γ_* = 0`, limsup form: `limsup_{d→∞} log Q(d) / log d = 0`. -/
theorem reading_gamma_limsup_zero (Qf : ℕ → ℕ) (hQ : IsQ Qf) :
    Filter.limsup (logRatio Qf) atTop = 0 := sorry

/-!
## Comments on the reading

* `Alg` has exactly the information flow of the model: seed, past responses, and
  output. Unrestricted computation between queries is any function of the seed and
  responses, so it is in `query` and `output` with no further bound.
* `Achievable` quantifies over all probability spaces of seeds `S : Type`. Using
  `Type` (universe 0) is harmless here since the statement is a proposition.
* Measurability in the seed of the query points and the output is in the structure
  (it is the "measurable" of the text). `Measurable (E d)` uses the Borel σ-algebra
  of the Euclidean norm, which is `EuclideanSpace`'s standard measurable structure.
* The brief's "adaptive, randomized": randomness is the seed `s`, adaptivity is the
  dependence of `query k` on earlier responses (`query_causal`).
-/

end

end ReaderC

