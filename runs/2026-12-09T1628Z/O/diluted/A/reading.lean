import Mathlib

/-!
# Blind reading A: the Mézard–Parisi formula for diluted spin glasses (`main:theorem`)

Written only from `sources/excerpts.tex` (abstract + section 2 "The model and the variational
principle"). Every definition below is mine. The claim is `reading_main`; `reading_wellposed`
records, as a separate claim, the finiteness remarks of the source (`model:trial-bounds` and the
integrability of `log Z_N`) which certify that the Bochner integrals used in `F_N` and `𝓑_r` are
not Mathlib junk values.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace ReaderDA

/-! ## Spins, interactions -/

/-- A spin `s ∈ {-1,1}` is encoded by a `Bool`; `sv s ∈ {-1, 1}` is its real value. -/
def sv (s : Bool) : ℝ := if s then 1 else -1

/-- The value space of the random interaction: real functions on `{-1,1}^p`.
It carries the product (= Borel) measurable structure of the finite-dimensional space ℝ^(2^p). -/
abbrev Θ (p : ℕ) : Type := (Fin p → Bool) → ℝ

/-- `B(θ) = max_s |θ(s)|` (the maximum over the finite nonempty set `{-1,1}^p`). -/
noncomputable def Bθ {p : ℕ} (θ : Θ p) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun s : Fin p → Bool => |θ s|)

/-! ## Hypotheses on the disorder laws -/

/-- `model:integrability`: `E B(θ) + E|h| < ∞`, stated with lower Lebesgue integrals in `[0,∞]`
(no integrability side condition, no junk value). -/
def Integrability {p : ℕ} (μθ : Measure (Θ p)) (μh : Measure ℝ) : Prop :=
  (∫⁻ t, ENNReal.ofReal (Bθ t) ∂μθ) + (∫⁻ x, ENNReal.ofReal |x| ∂μh) < ∞

/-- `model:factorization` together with `model:positivity`.

There is a probability space `(Ω, P)` carrying a random interaction `θ'` with law `μθ`
(i.e. an enlargement of the space on which `θ` lives), real random variables `a, b`, and random
functions `f_ℓ : {-1,1} → ℝ` (`ℓ = 1..p`) such that
* the `f_ℓ` are mutually independent and identically distributed ("independent copies of one random
  function"), and `b` is independent of the family `(f_ℓ)_ℓ`; `a` is unrestricted (it may depend on
  everything, as the source says);
* `a > 0` a.s.;
* for every spin tuple `s`, a.s. `e^{θ'(s)} = a (1 + b ∏_ℓ f_ℓ(s_ℓ))` and `|b ∏_ℓ f_ℓ(s_ℓ)| < 1`;
* `model:positivity`: for every `n ≥ 1`, `(-b)^n` is integrable (the "finite real expectation"
  reading) and `E[(-b)^n] ≥ 0`. The same `b` as in the representation is used. -/
def FactorizationPositivity (p : ℕ) (μθ : Measure (Θ p)) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (θ' : Ω → Θ p) (a b : Ω → ℝ) (f : Fin p → Ω → (Bool → ℝ)),
    Measurable θ' ∧ Measurable a ∧ Measurable b ∧ (∀ ℓ, Measurable (f ℓ)) ∧
    P.map θ' = μθ ∧
    iIndepFun f P ∧ (∀ ℓ ℓ', IdentDistrib (f ℓ) (f ℓ') P P) ∧
    IndepFun b (fun ω ℓ => f ℓ ω) P ∧
    (∀ᵐ ω ∂P, 0 < a ω) ∧
    (∀ s : Fin p → Bool, ∀ᵐ ω ∂P,
        Real.exp (θ' ω s) = a ω * (1 + b ω * ∏ ℓ, f ℓ ω (s ℓ))) ∧
    (∀ s : Fin p → Bool, ∀ᵐ ω ∂P, |b ω * ∏ ℓ, f ℓ ω (s ℓ)| < 1) ∧
    (∀ n : ℕ, 1 ≤ n → Integrable (fun ω => (-b ω) ^ n) P ∧ 0 ≤ ∫ ω, (-b ω) ^ n ∂P)

/-! ## The finite-volume model: `H_N`, `Z_N`, `F_N` -/

/-- `-H_N(σ) = Σ_{k<M} θ_k(σ_{i_{1,k}}, …, σ_{i_{p,k}}) + Σ_i h_i σ_i`
(the source's `k = 1..M_N` is re-indexed `k = 0..M-1`). -/
noncomputable def negH {p N : ℕ} (M : ℕ) (θs : ℕ → Θ p) (idx : ℕ → Fin p → Fin N)
    (h : Fin N → ℝ) (σ : Fin N → Bool) : ℝ :=
  (∑ k ∈ Finset.range M, θs k (fun ℓ => σ (idx k ℓ))) + ∑ i, h i * sv (σ i)

/-- `Z_N = Σ_{σ ∈ {-1,1}^N} e^{-H_N(σ)}` (a finite sum of positive terms, so `Z_N > 0`). -/
noncomputable def Z {p N : ℕ} (M : ℕ) (θs : ℕ → Θ p) (idx : ℕ → Fin p → Fin N)
    (h : Fin N → ℝ) : ℝ :=
  ∑ σ : Fin N → Bool, Real.exp (negH M θs idx h σ)

/-- The uniform law on `[N] = Fin N` (needs `N ≥ 1`). -/
noncomputable def unifFin (N : ℕ) [NeZero N] : Measure (Fin N) :=
  (PMF.uniformOfFintype (Fin N)).toMeasure

/-- Joint law of the disorder at size `N`: `M_N ~ Poisson(αN)`, an i.i.d. sequence `θ_k ~ μθ`
(only `k < M_N` is used), an i.i.d. sequence of index tuples `(i_{1,k},…,i_{p,k})` with i.i.d.
uniform entries in `[N]` (sampling with replacement), and i.i.d. fields `h_i ~ μh`, `i ∈ [N]`;
all families mutually independent (product measure). -/
noncomputable def disorder (p : ℕ) (α : ℝ) (μθ : Measure (Θ p)) (μh : Measure ℝ)
    (N : ℕ) [NeZero N] :
    Measure (ℕ × (ℕ → Θ p) × (ℕ → Fin p → Fin N) × (Fin N → ℝ)) :=
  (poissonMeasure (α * N).toNNReal).prod
    ((Measure.infinitePi fun _ : ℕ => μθ).prod
      ((Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin p => unifFin N).prod
        (Measure.pi fun _ : Fin N => μh)))

/-- `F_N = (1/N) E log Z_N`, for `N ≥ 1` (`F_0` is never used). -/
noncomputable def FN (p : ℕ) (α : ℝ) (μθ : Measure (Θ p)) (μh : Measure ℝ)
    (N : ℕ) [NeZero N] : ℝ :=
  (1 / (N : ℝ)) * ∫ ω, Real.log (Z ω.1 ω.2.1 ω.2.2.1 ω.2.2.2) ∂(disorder p α μθ μh N)

/-! ## Messages, `C_θ`, `U_θ` -/

/-- `q_x(s) = e^{xs} / (2 cosh x)`. -/
noncomputable def q (x : ℝ) (s : Bool) : ℝ := Real.exp (x * sv s) / (2 * Real.cosh x)

/-- `C_θ(x_1,…,x_p) = Σ_{s ∈ {-1,1}^p} e^{θ(s)} ∏_ℓ q_{x_ℓ}(s_ℓ)` (`model:edge`). -/
noncomputable def Cθ {p : ℕ} (θ : Θ p) (x : Fin p → ℝ) : ℝ :=
  ∑ s : Fin p → Bool, Real.exp (θ s) * ∏ ℓ, q (x ℓ) (s ℓ)

/-- The tuple `(s_1,…,s_{p-1}, ε) ∈ {-1,1}^p` (last coordinate `ε`; for `p ≥ 1` the coordinate
`ℓ` with `ℓ.val ≥ p-1` is exactly the last one). -/
def ext {p : ℕ} (s : Fin (p - 1) → Bool) (ε : Bool) : Fin p → Bool :=
  fun ℓ => if h : ℓ.val < p - 1 then s ⟨ℓ.val, h⟩ else ε

/-- `U_θ(x_1,…,x_{p-1}; ε) = log Σ_{s ∈ {-1,1}^{p-1}} e^{θ(s,ε)} ∏_ℓ q_{x_ℓ}(s_ℓ)`
(`model:site-message`; the argument of `log` is a sum of positive terms). -/
noncomputable def Uθ {p : ℕ} (θ : Θ p) (x : Fin (p - 1) → ℝ) (ε : Bool) : ℝ :=
  Real.log (∑ s : Fin (p - 1) → Bool, Real.exp (θ (ext s ε)) * ∏ ℓ, q (x ℓ) (s ℓ))

/-! ## The hierarchy `𝓜_1 = 𝓟(ℝ)`, `𝓜_{j+1} = 𝓟(𝓜_j)` -/

/-- A type with a topology and its Borel σ-field. -/
structure Lv where
  carrier : Type
  top : TopologicalSpace carrier
  ms : MeasurableSpace carrier
  borel : @BorelSpace carrier top ms

instance (X : Lv) : TopologicalSpace X.carrier := X.top
instance (X : Lv) : MeasurableSpace X.carrier := X.ms
instance (X : Lv) : BorelSpace X.carrier := X.borel

/-- `Lev 0 = ℝ` (messages), `Lev (j+1) = 𝓟(Lev j)` with the topology of weak convergence
(Mathlib's `ProbabilityMeasure` topology) and the BOREL σ-field of that topology (not Mathlib's
default Giry σ-field on `ProbabilityMeasure`). So `𝓜_j = Lev j` for `j ≥ 1`. -/
noncomputable def Lev : ℕ → Lv
  | 0 => ⟨ℝ, inferInstance, inferInstance, inferInstance⟩
  | j + 1 => ⟨ProbabilityMeasure (Lev j).carrier, inferInstance,
      borel (ProbabilityMeasure (Lev j).carrier),
      @BorelSpace.mk (ProbabilityMeasure (Lev j).carrier) inferInstance
        (borel (ProbabilityMeasure (Lev j).carrier)) rfl⟩

/-- An element of `𝓜_{j+1}` viewed as a (probability) measure on `𝓜_j` (`𝓜_0 := ℝ`). -/
def toPM {j : ℕ} (η : (Lev (j + 1)).carrier) : ProbabilityMeasure (Lev j).carrier := η

/-- An element of `𝓜_{j+1}` as a measure on `𝓜_j`. -/
noncomputable def law {j : ℕ} (η : (Lev (j + 1)).carrier) : Measure (Lev j).carrier :=
  (toPM η : Measure (Lev j).carrier)

instance law_isProb {j : ℕ} (η : (Lev (j + 1)).carrier) : IsProbabilityMeasure (law η) := by
  unfold law; infer_instance

/-! ## The power-mean operators `T_d`

For a finite set `L` of message labels and a nonnegative function `V` of the messages
`x ∈ ℝ^L` (the physical disorder being a fixed parameter inside `V`), `nestT k e V η` is
`T_0 V` for a hierarchy of depth `k` with exponents `e 0 = m_1 < … < e (k-1) = m_k`, as a function
of the level-0 measures `η = (η_0^ω)_{ω∈L} ∈ 𝓜_k^L`:

* `nestT 0 _ V x = V x` (depth 0: `T` omitted, the "η_0" are the messages themselves);
* `nestT (k+1) e V η = (∫ (nestT k (tail e) V η')^{e 0} d(⊗_ω η^ω)(η'))^{1/e 0}`.

By the Markov structure of `model:chain` (each label independently, `η_{d+1}^ω | η_d^ω ~ η_d^ω`),
`E[· | 𝓕_d]` with the physical disorder held fixed and only auxiliary messages integrated is the
integral over the next level against `⊗_ω η_d^ω`; thus `T_d V` at depth `r` is
`nestT (r-d) (m_{d+1},…,m_r) V (η_d)` and `T_0 V = nestT r m V η_0`, the OUTERMOST exponent is `m_1`
and the innermost `m_r`, matching the source's depth-two display.
Values are in `[0,∞]` with lower Lebesgue integrals, so there is no integrability junk; positive
exponents make `ENNReal` `rpow` junk-free (`0^y = 0`, `∞^y = ∞`). -/
noncomputable def nestT {L : Type} [Fintype L] :
    (k : ℕ) → (Fin k → ℝ) → ((L → ℝ) → ℝ≥0∞) → (L → (Lev k).carrier) → ℝ≥0∞
  | 0, _, V, x => V x
  | k + 1, e, V, η =>
      (∫⁻ η' : L → (Lev k).carrier, (nestT k (Fin.tail e) V η') ^ (e 0)
          ∂(Measure.pi fun ω => law (η ω))) ^ (1 / e 0)

/-! ## `V_s`, `V_e`, `𝓑_r`, `Φ_r` -/

/-- `V_s = ½ Σ_{ε=±1} exp(hε + Σ_{j=1}^k U_{θ_j}(x_1^j,…,x_{p-1}^j; ε))` (`model:vs`); the labels are
`(j, ℓ) ∈ Fin k × Fin (p-1)`, distinct from the labels of `V_e`. -/
noncomputable def Vs {p : ℕ} (k : ℕ) (θs : ℕ → Θ p) (h : ℝ) (x : Fin k × Fin (p - 1) → ℝ) : ℝ :=
  (1 / 2) * ∑ ε : Bool,
    Real.exp (h * sv ε + ∑ j : Fin k, Uθ (θs j) (fun ℓ => x (j, ℓ)) ε)

/-- `V_e = C_θ(x_1,…,x_p)` (`model:ve`), labels `Fin p`. -/
noncomputable def Ve {p : ℕ} (θ : Θ p) (x : Fin p → ℝ) : ℝ := Cθ θ x

/-- The randomness of the site term: `k ~ Poisson(αp)`, an i.i.d. sequence `θ_1, θ_2, … ~ μθ`,
`h ~ μh`, and for every possible label `(j, ℓ) ∈ ℕ × Fin (p-1)` an independent `η_0^{(j,ℓ)} ~ ζ`
(only the labels `j < k` are used); all independent. -/
noncomputable def siteLaw (p : ℕ) (α : ℝ) (μθ : Measure (Θ p)) (μh : Measure ℝ) (r : ℕ)
    (ζ : (Lev (r + 1)).carrier) :
    Measure (ℕ × (ℕ → Θ p) × ℝ × (ℕ × Fin (p - 1) → (Lev r).carrier)) :=
  (poissonMeasure (α * p).toNNReal).prod
    ((Measure.infinitePi fun _ : ℕ => μθ).prod
      (μh.prod (Measure.infinitePi fun _ : ℕ × Fin (p - 1) => law ζ)))

/-- `T_0 V_s` as a function of the site randomness. -/
noncomputable def T0Vs {p : ℕ} (r : ℕ) (m : Fin r → ℝ)
    (ω : ℕ × (ℕ → Θ p) × ℝ × (ℕ × Fin (p - 1) → (Lev r).carrier)) : ℝ≥0∞ :=
  nestT r m (fun x => ENNReal.ofReal (Vs ω.1 ω.2.1 ω.2.2.1 x))
    (fun jl : Fin ω.1 × Fin (p - 1) => ω.2.2.2 (jl.1.val, jl.2))

/-- The randomness of the edge term: `θ ~ μθ` and `η_0^ℓ ~ ζ` i.i.d. for `ℓ ∈ Fin p`. -/
noncomputable def edgeLaw (p : ℕ) (μθ : Measure (Θ p)) (r : ℕ) (ζ : (Lev (r + 1)).carrier) :
    Measure (Θ p × (Fin p → (Lev r).carrier)) :=
  μθ.prod (Measure.pi fun _ : Fin p => law ζ)

/-- `T_0 V_e` as a function of the edge randomness. -/
noncomputable def T0Ve {p : ℕ} (r : ℕ) (m : Fin r → ℝ) (ω : Θ p × (Fin p → (Lev r).carrier)) :
    ℝ≥0∞ :=
  nestT r m (fun x => ENNReal.ofReal (Ve ω.1 x)) ω.2

/-- Admissible parameters `0 < m_1 < ⋯ < m_r < 1` (vacuous for `r = 0`). -/
def Admissible {r : ℕ} (m : Fin r → ℝ) : Prop := StrictMono m ∧ ∀ i, 0 < m i ∧ m i < 1

/-- `𝓑_r(ζ, m) = log 2 + E log T_0 V_s − α(p−1) E log T_0 V_e` (`model:functional`), for
`ζ ∈ 𝓜_{r+1}`. At `r = 0` this is `𝓑_0(ζ)`, `ζ ∈ 𝓟(ℝ)`, with the messages i.i.d. `ζ` and no `T`.
`(T_0 V).toReal` and `Real.log` are junk-free because `e^{-c} ≤ T_0 V ≤ e^{c}` (see
`reading_wellposed`); the Bochner integrals are of integrable functions (same theorem). -/
noncomputable def Bfun (p : ℕ) (α : ℝ) (μθ : Measure (Θ p)) (μh : Measure ℝ) (r : ℕ)
    (ζ : (Lev (r + 1)).carrier) (m : Fin r → ℝ) : ℝ :=
  Real.log 2 + (∫ ω, Real.log (T0Vs r m ω).toReal ∂(siteLaw p α μθ μh r ζ))
    - α * ((p : ℝ) - 1) * ∫ ω, Real.log (T0Ve r m ω).toReal ∂(edgeLaw p μθ r ζ)

/-- `Φ_r = inf_{ζ, m} 𝓑_r(ζ, m)`, computed in `EReal` (the index set is nonempty: Dirac laws and
e.g. `m_i = (i+1)/(r+1)`; an unbounded-below family would give `⊥`, not a junk real). -/
noncomputable def Phi (p : ℕ) (α : ℝ) (μθ : Measure (Θ p)) (μh : Measure ℝ) (r : ℕ) : EReal :=
  ⨅ (ζ : (Lev (r + 1)).carrier) (m : Fin r → ℝ) (_ : Admissible m),
    (Bfun p α μθ μh r ζ m : EReal)

/-! ## The claim -/

/-- `main:theorem`: under `model:integrability`–`model:positivity` the thermodynamic limit of
`F_N` exists as a finite real number `L` and `L = inf_{r ≥ 0} Φ_r` (infimum in `EReal`, so the
statement also asserts that this infimum is finite). -/
theorem reading_main (p : ℕ) (hp2 : 2 ≤ p) (hpe : Even p) (α : ℝ) (hα : 0 < α)
    (μθ : Measure (Θ p)) [IsProbabilityMeasure μθ] (μh : Measure ℝ) [IsProbabilityMeasure μh]
    (hint : Integrability μθ μh) (hfac : FactorizationPositivity p μθ) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => FN p α μθ μh (n + 1)) atTop (𝓝 L) ∧
      (L : EReal) = ⨅ r : ℕ, Phi p α μθ μh r := by
  sorry

/-- Well-posedness remarks of the source (not part of `main:theorem`, but they certify that the
integrals above are genuine): `log Z_N` is integrable for `N ≥ 1`; for every `r`, `ζ`, admissible
`m`, the trial bounds `model:trial-bounds` hold pointwise in multiplicative form
(`e^{-c} ≤ T_0 V ≤ e^{c}`, which excludes `T_0 V ∈ {0, ∞}`), and `log T_0 V_s`, `log T_0 V_e`
are integrable. -/
theorem reading_wellposed (p : ℕ) (hp2 : 2 ≤ p) (α : ℝ) (hα : 0 < α)
    (μθ : Measure (Θ p)) [IsProbabilityMeasure μθ] (μh : Measure ℝ) [IsProbabilityMeasure μh]
    (hint : Integrability μθ μh) :
    (∀ n : ℕ, Integrable (fun ω => Real.log (Z ω.1 ω.2.1 ω.2.2.1 ω.2.2.2))
        (disorder p α μθ μh (n + 1))) ∧
    ∀ (r : ℕ) (ζ : (Lev (r + 1)).carrier) (m : Fin r → ℝ), Admissible m →
      (∀ ω, ENNReal.ofReal (Real.exp (-(|ω.2.2.1| + ∑ j ∈ Finset.range ω.1, Bθ (ω.2.1 j))))
              ≤ T0Vs (p := p) r m ω ∧
            T0Vs (p := p) r m ω
              ≤ ENNReal.ofReal (Real.exp (|ω.2.2.1| + ∑ j ∈ Finset.range ω.1, Bθ (ω.2.1 j)))) ∧
      (∀ ω, ENNReal.ofReal (Real.exp (-Bθ ω.1)) ≤ T0Ve (p := p) r m ω ∧
            T0Ve (p := p) r m ω ≤ ENNReal.ofReal (Real.exp (Bθ ω.1))) ∧
      Integrable (fun ω => Real.log (T0Vs r m ω).toReal) (siteLaw p α μθ μh r ζ) ∧
      Integrable (fun ω => Real.log (T0Ve r m ω).toReal) (edgeLaw p μθ r ζ) := by
  sorry

/-! ## Sanity checks of the definitions (no `sorry`) -/

/-- The σ-field on `𝓜_{j+1}` is the Borel σ-field of the weak topology, not the Giry one. -/
example (j : ℕ) : (inferInstance : MeasurableSpace (Lev (j + 1)).carrier)
    = borel (ProbabilityMeasure (Lev j).carrier) := rfl

/-- `𝓜_0` (messages) is `ℝ` with its usual measurable structure. -/
example : (Lev 0).carrier = ℝ := rfl

/-- `ext s ε` puts `ε` in the last slot: `(s_1, ε)` for `p = 2`. -/
example : ext (p := 2) (fun _ => true) false = ![true, false] := by decide

/-- Depth one: `T_0 V = (∫ V^{m_1} d(⊗η_0))^{1/m_1}`. -/
example {L : Type} [Fintype L] (m : Fin 1 → ℝ) (V : (L → ℝ) → ℝ≥0∞) (η : L → (Lev 1).carrier) :
    nestT 1 m V η = (∫⁻ x, V x ^ (m 0) ∂(Measure.pi fun ω => law (η ω))) ^ (1 / m 0) := rfl

/-- Depth two: `T_0 V = (E_{η_1}[(E_x[V^{m_2} | η_1])^{m_1/m_2} | η_0])^{1/m_1}`, outer exponent `m_1`. -/
example {L : Type} [Fintype L] (m : Fin 2 → ℝ) (V : (L → ℝ) → ℝ≥0∞) (η : L → (Lev 2).carrier) :
    nestT 2 m V η = (∫⁻ η₁, ((∫⁻ x, V x ^ (m 1) ∂(Measure.pi fun ω => law (η₁ ω))) ^ (1 / m 1))
      ^ (m 0) ∂(Measure.pi fun ω => law (η ω))) ^ (1 / m 0) := rfl

/-! ## Ambiguities and choices

1. Sign conventions. `-H_N(σ) = Σ_k θ_k(σ_{i_{·,k}}) + Σ_i h_i σ_i` and `Z_N = Σ_σ e^{-H_N(σ)}`
   exactly as written; `F_N = (1/N) E log Z_N` is the (positive-sign) pressure, no `-1/β`.
2. Poisson parameter: `M_N ~ Poisson(αN)` via `poissonMeasure (α*N).toNNReal`; `k ~ Poisson(αp)` via
   `poissonMeasure (α*p).toNNReal`. `toNNReal` is not lossy since `α > 0`.
3. Indices: each `i_{ℓ,k}` uniform on `[N]` = `Fin N`, all independent (product of uniform laws),
   hence with replacement (repeated indices inside one interaction are allowed).
   Infinite i.i.d. sequences `θ_k`, `(i_{·,k})` are drawn (`Measure.infinitePi`) and only `k < M_N`
   enter `H_N`; this is the standard construction of a Poisson number of i.i.d. copies.
4. Random function / random variable: represented by laws `μθ` on `ℝ^{{-1,1}^p}` (product =
   Borel σ-field) and `μh` on `ℝ`, both probability measures; "independent copies" = product
   measures. The model only depends on these laws.
5. Representation `model:factorization`: quantified as the existence of SOME probability space
   carrying `(θ', a, b, f_1..f_p)` with `θ' ~ μθ` (a coupling); `f_ℓ : Bool → ℝ` i.i.d. random
   functions, `b ⫫ (f_ℓ)_ℓ`; `a` arbitrary (may depend on everything) with `a > 0` a.s.; the identity
   and the strict bound `|b ∏ f_ℓ(s_ℓ)| < 1` hold a.s. for every `s` (equivalently a.s. for all `s`,
   since `{-1,1}^p` is finite). The degenerate case `b = 0` is allowed by this formulation.
6. Positivity: for every `n ≥ 1`, `(-b)^n` integrable and `∫ (-b)^n ≥ 0` ("finite real expectation").
   Making integrability part of the hypothesis is the literal reading; the source says it is
   automatic in the nondegenerate case.
7. Integrability `model:integrability`: as a sum of two lower Lebesgue integrals `< ∞` (no
   Bochner junk). `B(θ)` is `Finset.sup'` over the nonempty finite set of spin tuples.
8. `F_N` for `N = 0` is not defined; the sequence is `n ↦ F_{n+1}`, so the limit is over `N ≥ 1`,
   with ordinary convergence `Tendsto … atTop (𝓝 L)` in ℝ. `Z_N > 0`, so `Real.log` is not at its
   junk value 0; integrability of `log Z_N` (so the Bochner integral is not junk) is asserted in
   `reading_wellposed` (it follows from `|log Z_N| ≤ N log 2 + Σ_{k<M_N} B(θ_k) + Σ_i |h_i|`).
9. Hierarchy: `𝓜_0 := ℝ`, `𝓜_{j+1} = ProbabilityMeasure 𝓜_j` with Mathlib's weak-convergence
   topology and the Borel σ-field of that topology (explicitly, overriding Mathlib's Giry σ-field
   instance on `ProbabilityMeasure`; for these Polish spaces they agree, but I followed the text).
10. Conditional expectations / `T_d`: realised as nested integrals (`nestT`) using the Markov
   property of the chain: given `𝓕_d` (disorder + `η_0..η_d`), the remaining randomness of the
   auxiliary messages depends only on `η_d = (η_d^ω)_ω` and has law `⊗_ω η_d^ω` at the next level;
   the physical disorder is a fixed parameter of `V` ("only auxiliary messages are integrated").
   Nesting: `T_r V = V`, `T_d V = (E[(T_{d+1}V)^{m_{d+1}} | 𝓕_d])^{1/m_{d+1}}`, so the outermost
   exponent is `m_1`, the innermost `m_r` (checked against the depth-two display by `rfl` above).
   Values in `[0,∞]` with `∫⁻`: no integrability junk; `ENNReal` rpow with positive exponents.
   For measurable integrands `∫⁻` is the expectation; the integrands here are continuous in the
   weak topologies, hence Borel measurable.
11. `r = 0`: the same definitions with `ζ ∈ 𝓜_1 = 𝓟(ℝ)`, `η_0 = x` (messages i.i.d. `ζ`), `T`
   omitted (`nestT 0 _ V = V`), `m : Fin 0 → ℝ` vacuous. This gives `𝓑_0(ζ)`, `Φ_0`.
12. Labels: `V_s` uses labels `(j, ℓ) ∈ Fin k × Fin (p-1)`, `V_e` uses `Fin p`; `V_s` and `V_e` are in
   separate expectations, each with its own fresh `θ` (and `θ_1, θ_2, …` for `V_s`) and `h`.
   For `V_s`, labels are drawn for all `(j, ℓ) ∈ ℕ × Fin (p-1)` and only `j < k` are used.
13. `𝓑_r` uses Bochner integrals of `log (T_0 V).toReal`. Bad cases would be `T_0 V = ∞` (toReal = 0,
   log 0 = 0) or `T_0 V = 0` or non-integrability (integral = 0); all are excluded by the source's
   `model:trial-bounds`, which `reading_wellposed` asserts in multiplicative form plus integrability.
   `α(p-1)` is computed in ℝ (`(p:ℝ) - 1`), no ℕ subtraction. `p - 1` in `Fin (p-1)` is ℕ
   subtraction but `p ≥ 2`, so it is the true `p-1`.
14. Infima: `Φ_r = ⨅_{ζ, m admissible} 𝓑_r(ζ, m)` and `inf_{r≥0} Φ_r` are taken in `EReal`, where
   `⨅` of an empty set is `⊤` and an unbounded-below family gives `⊥` (no junk real). The index sets
   are nonempty (Dirac measures; `m_i = (i+1)/(r+1)`). Since `|𝓑_r| ≤ log 2 + α p E B + E|h|`
   (from the trial bounds and `E k = αp`), each `Φ_r` and the overall infimum are finite;
   `reading_main` asserts this finiteness anyway, by equating the infimum with the real limit `L`.
15. Finiteness of the limit: "the thermodynamic limit exists" is read as convergence in ℝ to a
   finite `L`; `F_N` is bounded by `log 2 + α p E B + E|h|`-type bounds, so this is the natural
   reading, and the theorem's equation then forces the infimum to be finite.
16. Even `p ≥ 2` and `α > 0` are hypotheses; the model data are fixed independently of `N`.
-/

end ReaderDA
