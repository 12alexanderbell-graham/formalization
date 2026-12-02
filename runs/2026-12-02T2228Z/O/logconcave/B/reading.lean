import Mathlib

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
