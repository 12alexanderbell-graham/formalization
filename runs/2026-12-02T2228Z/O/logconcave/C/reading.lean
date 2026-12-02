import Mathlib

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
