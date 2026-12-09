import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace ReaderDB

/-! ## Spins, interactions -/

/-- spin value ±1 of a `Bool` (`true ↦ 1`, `false ↦ -1`). -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

abbrev Spins (p : ℕ) := Fin p → Bool
/-- a real function on `{-1,1}^p` -/
abbrev Theta (p : ℕ) := Spins p → ℝ

/-- `B(θ) = max_s |θ(s)|` -/
noncomputable def Bnorm {p : ℕ} (θ : Theta p) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun s => |θ s|)

/-- Poisson weight `e^{-λ} λ^k / k!`. -/
noncomputable def poissonW (lam : ℝ) (k : ℕ) : ℝ := Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)

/-- A representation `e^θ = a (1 + b ∏ f_ℓ(s_ℓ))` of the law `μθ` of θ, on some probability space.
`a > 0` a.s., strict bound a.s., `f_ℓ` iid, `b` independent of `(f_ℓ)`; `a` unrestricted. -/
structure Representation (p : ℕ) (μθ : Measure (Theta p)) where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  P : Measure Ω
  [isProb : IsProbabilityMeasure P]
  θ : Ω → Theta p
  a : Ω → ℝ
  b : Ω → ℝ
  f : Fin p → Ω → (Bool → ℝ)
  θ_meas : Measurable θ
  a_meas : Measurable a
  b_meas : Measurable b
  f_meas : ∀ ℓ, Measurable (f ℓ)
  law : P.map θ = μθ
  a_pos : ∀ᵐ ω ∂P, 0 < a ω
  factor : ∀ᵐ ω ∂P, ∀ s : Spins p,
    Real.exp (θ ω s) = a ω * (1 + b ω * ∏ ℓ, f ℓ ω (s ℓ))
  bound : ∀ᵐ ω ∂P, ∀ s : Spins p, |b ω * ∏ ℓ, f ℓ ω (s ℓ)| < 1
  f_indep : iIndepFun f P
  f_ident : ∀ ℓ ℓ', IdentDistrib (f ℓ) (f ℓ') P P
  b_indep : IndepFun b (fun ω ℓ => f ℓ ω) P

attribute [instance] Representation.mΩ Representation.isProb

/-- `E[(-b)^n] ≥ 0` for `n ≥ 1`, as finite real expectations (`(-b)^n` integrable). -/
def Representation.Positive {p : ℕ} {μθ : Measure (Theta p)} (R : Representation p μθ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → Integrable (fun ω => (-R.b ω) ^ n) R.P ∧ 0 ≤ ∫ ω, ((-R.b ω) ^ n) ∂(R.P)

/-! ## Finite-N model -/

/-- uniform probability on `Fin N` (zero measure for `N = 0`, never used there). -/
noncomputable def unif (N : ℕ) : Measure (Fin N) := ((N : ℝ≥0)⁻¹) • (Measure.count : Measure (Fin N))

instance (N : ℕ) : IsFiniteMeasure (unif N) := by unfold unif; infer_instance

section Model
variable {p : ℕ}

/-- `-H_N(σ)` -/
noncomputable def negH (N M : ℕ) (θs : Fin M → Theta p) (idx : Fin M → Fin p → Fin N)
    (h : Fin N → ℝ) (σ : Fin N → Bool) : ℝ :=
  ∑ k, θs k (fun ℓ => σ (idx k ℓ)) + ∑ i, h i * sgn (σ i)

noncomputable def Zfun (N M : ℕ) (θs : Fin M → Theta p) (idx : Fin M → Fin p → Fin N)
    (h : Fin N → ℝ) : ℝ := ∑ σ : Fin N → Bool, Real.exp (negH N M θs idx h σ)

variable (μθ : Measure (Theta p)) (μh : Measure ℝ) [IsProbabilityMeasure μθ] [IsProbabilityMeasure μh]

/-- joint law of `(θ_k)_{k<M}, (i_{ℓ,k}), (h_i)` for given `N, M`. -/
noncomputable def disorderLaw (N M : ℕ) :
    Measure ((Fin M → Theta p) × (Fin M → Fin p → Fin N) × (Fin N → ℝ)) :=
  (Measure.pi fun _ : Fin M => μθ).prod
    ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin p => unif N).prod
      (Measure.pi fun _ : Fin N => μh))

/-- `E log Z_N`, conditioning on `M_N = M` (Poisson(αN) mixture). -/
noncomputable def ElogZ (α : ℝ) (N : ℕ) : ℝ :=
  ∑' M : ℕ, poissonW (α * N) M *
    ∫ ω, Real.log (Zfun N M ω.1 ω.2.1 ω.2.2) ∂(disorderLaw μθ μh N M)

/-- `F_N = (1/N) E log Z_N` (for `N = 0` the factor `1/0 = 0`, so `F_0 = 0`). -/
noncomputable def Fpress (α : ℝ) (N : ℕ) : ℝ := (1 / (N : ℝ)) * ElogZ μθ μh α N

end Model

/-! ## Messages: the tower `𝓜_1 = 𝒫(ℝ)`, `𝓜_{j+1} = 𝒫(𝓜_j)`; `Msg 0 = ℝ`, `Msg j = 𝓜_j`. -/

/-- probability measures with the weak topology and its Borel σ-field (not Mathlib's Giry one). -/
def PM (α : Type) [MeasurableSpace α] : Type := ProbabilityMeasure α

instance (α : Type) [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α] :
    TopologicalSpace (PM α) := inferInstanceAs (TopologicalSpace (ProbabilityMeasure α))
instance (α : Type) [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α] :
    MeasurableSpace (PM α) := borel (PM α)
instance (α : Type) [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α] :
    BorelSpace (PM α) := ⟨rfl⟩

def PM.meas {α : Type} [MeasurableSpace α] (η : PM α) : Measure α :=
  ProbabilityMeasure.toMeasure (show ProbabilityMeasure α from η)

instance PM.isProb {α : Type} [MeasurableSpace α] (η : PM α) : IsProbabilityMeasure η.meas :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityMeasure.toMeasure
    (show ProbabilityMeasure α from η)))

structure Lvl where
  α : Type
  [t : TopologicalSpace α]
  [m : MeasurableSpace α]
  [b : BorelSpace α]

def lvl : ℕ → Lvl
  | 0 => ⟨ℝ⟩
  | j + 1 =>
    letI := (lvl j).t
    letI := (lvl j).m
    haveI := (lvl j).b
    ⟨PM (lvl j).α⟩

abbrev Msg (j : ℕ) : Type := (lvl j).α
instance (j : ℕ) : TopologicalSpace (Msg j) := (lvl j).t
instance (j : ℕ) : MeasurableSpace (Msg j) := (lvl j).m
instance (j : ℕ) : BorelSpace (Msg j) := (lvl j).b

/-- the measure on `Msg n` carried by an element of `Msg (n+1)`. -/
def Msg.meas {n : ℕ} (η : Msg (n + 1)) : Measure (Msg n) := PM.meas (α := Msg n) η

instance {n : ℕ} (η : Msg (n + 1)) : IsProbabilityMeasure η.meas :=
  PM.isProb (α := Msg n) η

/-! ## Edge and site messages -/

noncomputable def qx (x : ℝ) (s : Bool) : ℝ := Real.exp (x * sgn s) / (2 * Real.cosh x)

/-- `C_θ(x_1..x_p)` -/
noncomputable def Ctheta {p : ℕ} (θ : Theta p) (x : Fin p → ℝ) : ℝ :=
  ∑ s : Spins p, Real.exp (θ s) * ∏ ℓ, qx (x ℓ) (s ℓ)

/-- the `p`-tuple `(s_1..s_{p-1}, ε)`. -/
def extend {p : ℕ} (s : Fin (p - 1) → Bool) (ε : Bool) : Spins p :=
  fun ℓ => if h : (ℓ : ℕ) < p - 1 then s ⟨ℓ, h⟩ else ε

/-- `U_θ(x_1..x_{p-1}; ε)` -/
noncomputable def Utheta {p : ℕ} (θ : Theta p) (x : Fin (p - 1) → ℝ) (ε : Bool) : ℝ :=
  Real.log (∑ s : Fin (p - 1) → Bool, Real.exp (θ (extend s ε)) * ∏ ℓ, qx (x ℓ) (s ℓ))

/-- `V_s` for `k` neighbours; labels `(j, ℓ)`. -/
noncomputable def Vs {p k : ℕ} (θs : Fin k → Theta p) (h : ℝ) (x : Fin k × Fin (p - 1) → ℝ) : ℝ :=
  (1 / 2) * ∑ ε : Bool, Real.exp (h * sgn ε + ∑ j, Utheta (θs j) (fun ℓ => x (j, ℓ)) ε)

/-- `V_e = C_θ(x_1..x_p)`; labels `ℓ : Fin p`. -/
noncomputable def Ve {p : ℕ} (θ : Theta p) (x : Fin p → ℝ) : ℝ := Ctheta θ x

/-! ## Nested power means -/

/-- `T_d V` with `n = r - d` levels remaining, as a function of the states
`(η_d^ω)_ω ∈ (Msg n)^L`; `m i` is `m_i` (only `i = 1..r` used); physical disorder is inside `V`.
`T_r V = V` (n = 0, the states are the messages `x^ω ∈ ℝ`); for `n+1`:
`T = (∫ (T_{n})^{m_{r-n}} d ⊗_ω η^ω)^{1/m_{r-n}}`. -/
noncomputable def Tpm {L : Type} [Fintype L] (m : ℕ → ℝ) (r : ℕ) (V : (L → ℝ) → ℝ) :
    (n : ℕ) → (L → Msg n) → ℝ
  | 0, x => V x
  | n + 1, η =>
    (∫ y, (Tpm m r V n y) ^ (m (r - n)) ∂(Measure.pi fun ω => (η ω).meas)) ^ (1 / m (r - n))

/-- `E log T_0 V` with `η_0^ω` iid `~ ζ`. -/
noncomputable def ElogT {L : Type} [Fintype L] (m : ℕ → ℝ) (r : ℕ) (ζ : Msg (r + 1))
    (V : (L → ℝ) → ℝ) : ℝ :=
  ∫ η, Real.log (Tpm m r V r η) ∂(Measure.pi fun _ : L => ζ.meas)

section Functional
variable {p : ℕ} (α : ℝ) (μθ : Measure (Theta p)) (μh : Measure ℝ)
  [IsProbabilityMeasure μθ] [IsProbabilityMeasure μh]

/-- `𝓑_r(ζ, m)`; for `r = 0` this is `𝓑_0(ζ)` (ζ ∈ 𝒫(ℝ), no power means). -/
noncomputable def Bfun (r : ℕ) (m : ℕ → ℝ) (ζ : Msg (r + 1)) : ℝ :=
  Real.log 2
    + (∑' k : ℕ, poissonW (α * p) k *
        ∫ ω, ElogT m r ζ (Vs (p := p) (k := k) ω.1 ω.2) ∂((Measure.pi fun _ : Fin k => μθ).prod μh))
    - α * ((p : ℝ) - 1) * ∫ θ, ElogT m r ζ (Ve θ) ∂μθ

/-- `0 < m_1 < … < m_r < 1`. -/
def Adm (r : ℕ) (m : ℕ → ℝ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ r → 0 < m i ∧ m i < 1) ∧ ∀ i j, 1 ≤ i → i < j → j ≤ r → m i < m j

/-- `Φ_r = inf_{ζ, m} 𝓑_r` (a real `sInf`: set nonempty and bounded below, see comments). -/
noncomputable def Phi (r : ℕ) : ℝ :=
  sInf {b : ℝ | ∃ (ζ : Msg (r + 1)) (m : ℕ → ℝ), Adm r m ∧ b = Bfun α μθ μh r m ζ}

end Functional

/-- Main theorem: `F_N → inf_{r ≥ 0} Φ_r`, the limit being a real number. -/
theorem reading_main (p : ℕ) (hp : Even p) (hp2 : 2 ≤ p) (α : ℝ) (hα : 0 < α)
    (μθ : Measure (Theta p)) (μh : Measure ℝ) [IsProbabilityMeasure μθ] [IsProbabilityMeasure μh]
    (hint : Integrable (fun θ : Theta p => Bnorm θ) μθ ∧ Integrable (fun h : ℝ => |h|) μh)
    (hfac : ∃ R : Representation p μθ, R.Positive) :
    Tendsto (fun N : ℕ => Fpress μθ μh α N) atTop (𝓝 (⨅ r : ℕ, Phi α μθ μh r)) := sorry

/-
AMBIGUITIES AND CHOICES (reader B)

Finiteness. The statement `Tendsto F atTop (𝓝 (⨅ r, Φ r))` has target in ℝ, so it asserts that the limit
exists as a REAL number and equals the real iInf. Finiteness is not hypothesised; it is part of the claim.
It is in fact true (not proved here): |F_N| <= log 2 + E|h| + αp E B, and by the trial bounds
(model:trial-bounds) every 𝓑_r is in [-(E|h| + α(2p-1)E B) , log2 + E|h| + αp E B]-ish range, uniformly in
(r, ζ, m). So each Φ_r set is nonempty (ζ = Dirac at any point of the nonempty Msg r, m_i = i/(r+1)) and
bounded below, so `sInf` is the genuine infimum, never the junk value 0; and `⨅ r` over ℕ of a family bounded
below (by the same uniform constant) is the genuine infimum (iInf on ℝ of unbounded-below or empty gives 0).

Signs. -H_N = Σθ_k + Σ h_iσ_i, Z_N = Σ exp(-H_N), F_N = (1/N) E log Z_N, no minus sign on the pressure,
exactly as in the source. σ_i ∈ {-1,1} is `Bool` through `sgn`; tuples s ∈ {-1,1}^p are `Fin p → Bool`.
Poisson: M_N ~ Poisson(αN) weight exp(-αN)(αN)^M/M!, k ~ Poisson(αp) (parameter α·p, as written).
Indices i_{ℓ,k} independent uniform on [N] = Fin N, so WITH replacement (a function `Fin M → Fin p → Fin N`
under a product of uniform measures, no distinctness). I realise E over (M_N, θ_k, indices, h_i) as
Σ_M Poisson-weight(M) × ∫ over the finite product law with M copies; this equals the joint expectation
because M_N is independent of the rest. The `tsum` would be junk 0 if not summable; it is summable since
|log Z_N| <= N log 2 + Σ_{k<=M} B(θ_k) + Σ|h_i| (E-integrable). Bochner integrals: integrands are
measurable (finite compositions of continuous maps; for nested T, Giry-kernel measurability, not proved) and
integrable by trial-bounds, so no junk 0 arises. `Real.log` is only applied to positive numbers
(Z_N >= e^{-bounded} > 0; V_s, V_e, T V > 0 as sums of exponentials / positive rpow of positive integrals),
`rpow` bases are positive, divisions by cosh, m_i, 2 are by nonzero numbers on the admissible set.
Outside Adm (m_i <= 0 etc.) the values are junk, but only Adm values enter Φ_r.
N = 0: F_0 = (1/0) * ... = 0; irrelevant for the limit (Tendsto atTop). The limit is over all N, eventually N >= 1.
`unif 0` is the zero measure, harmless since N = 0 is never used in the limit; for N >= 1 it is the
uniform probability.

Law of θ and the representation. "θ random real function" = a probability measure `μθ` on
`Spins p → ℝ` (product σ-algebra); h = probability measure `μh` on ℝ. Only the laws matter for F_N, Φ_r.
The hypothesis `model:factorization` quantifies: EXISTS a probability space Ω (any, in Type) with random
variables θ' (of law μθ, pushforward), a, b real, f_ℓ : Bool → ℝ valued, such that a.s. a > 0,
exp θ'(s) = a(1 + b ∏ f_ℓ(s_ℓ)) for all s, |b ∏ f_ℓ(s_ℓ)| < 1 for all s, (f_ℓ) iid (iIndepFun + identical
distributions), b independent of the family (f_ℓ), a arbitrary (may depend on all). Reading "a.s. for all s"
is equivalent to "for every tuple, a.s." (finite set). Positivity: for the SAME representation, for all
n >= 1, (-b)^n is integrable and E[(-b)^n] >= 0 ("finite real expectations"). Spin-independent case: b = 0
is a legitimate representation (bound 0 < 1, independence trivial). I take the representation on an
arbitrary space rather than requiring θ itself to be built from it, because only the law of θ matters.
`model:integrability`: E B(θ) + E|h| < ∞ is two `Integrable` statements (B >= 0, |h| >= 0, so equivalent).
Even p, p >= 2, α > 0 are hypotheses (p even is not used by definitions; p - 1 in ℕ is safe as p >= 2).

Messages and hierarchy. 𝓜_1 = 𝒫(ℝ), 𝓜_{j+1} = 𝒫(𝓜_j) are `Msg j` for j >= 1 (Msg 0 = ℝ is the base),
built by recursion on a bundle `Lvl` (topology, σ-field, BorelSpace) with `PM α = ProbabilityMeasure α`,
weak topology, and the BOREL σ-field of that topology (I override Mathlib's Giry σ-algebra with `borel`;
for Polish spaces they agree, but I did not rely on it). Measures are probability measures (subtype),
so the labelled product `Measure.pi` is a probability measure. ζ ∈ 𝓜_{r+1} = Msg (r+1) is a probability
measure on Msg r. For r = 0, ζ ∈ Msg 1 = 𝒫(ℝ) and `Tpm` with n = 0 is V itself, so 𝓑_0(ζ) is the same
formula with x^ω iid ζ (the "T_d omitted" convention falls out).

Sampling chain and conditional expectations. A label's chain η_0 ~ ζ, η_{d+1} | η_d ~ η_d, x | η_{r-1} ~ η_{r-1}
is not built as random variables; instead the nested conditional expectation is written as an iterated
integral. State at depth d is (η_d^ω)_ω ∈ (Msg(r-d))^L over the label set L. Given 𝓕_d, labels are
independent and η_{d+1}^ω ~ η_d^ω, so E[· | 𝓕_d] = ∫ · d(⊗_ω η_d^ω) (Measure.pi of the labels' measures);
physical disorder is a parameter of V and held fixed ("only auxiliary messages integrated"). This is
`Tpm`: at stage n+1 (d = r-n-1) the exponent is m_{d+1} = m_{r-n}; innermost (n = 0 → 1) uses m_r, outermost
(n = r-1 → r) uses m_1, T_0V = (E_{η_1}[(E_x[V^{m_2}|η_1])^{m_1/m_2} | η_0])^{1/m_1} as displayed, since
((E[W^{m_2}])^{1/m_2})^{m_1} = (E[W^{m_2}])^{m_1/m_2} matches nesting of power means (the rpow identity
holds for positive bases). Then E log T_0 V averages η_0^ω iid ζ over all labels (`ElogT`), the
disorder is integrated outside the η-integral (order of Bochner integrals is immaterial by Fubini on
bounded-by-integrable functions).
Labels: V_s uses labels (j, ℓ) ∈ Fin k × Fin (p-1) (distinct for each j, ℓ), V_e uses Fin p, and V_s, V_e
are treated in SEPARATE expectations (E log T_0 V_s and E log T_0 V_e), so their labels need not be
distinguished from one another. k ~ Poisson(αp) independent of θ_j, h, the messages; E over k is the tsum.
Disorder in V_s: (θ_1..θ_k) iid μθ and h ~ μh as a product measure; in V_e: θ ~ μθ.
U_θ(x_1..x_{p-1}; ε) uses the tuple (s_1..s_{p-1}, ε) built by `extend` (to avoid Fin casts).
Spins use q_x(s) = e^{xs}/(2 cosh x) via `qx`.

Φ_r. 𝓑_r ranges over ζ ∈ Msg (r+1) (any probability measure on 𝓜_r) and m : ℕ → ℝ with
0 < m_1 < … < m_r < 1 (`Adm`); values of m outside 1..r are irrelevant. The empty case does not occur
(see Finiteness), nor unboundedness. Φ_0 ranges over ζ ∈ 𝒫(ℝ) only.
Not proved / assumed rather than checked in Lean: measurability of the nested integrands (needed so that
Bochner integrals are the intended ones), finiteness of 𝓑_r (model:trial-bounds), nonemptiness/bounds of Φ_r.
-/

end ReaderDB
