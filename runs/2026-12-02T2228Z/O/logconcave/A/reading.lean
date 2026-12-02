import Mathlib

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
