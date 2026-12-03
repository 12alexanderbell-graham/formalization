import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)

/-!
# Blind reading A of O135: bounded recovery for modular spectral averages

The von Neumann algebra is a `VonNeumannAlgebra H` acting on a complex Hilbert space `H`, in
standard form through a cyclic and separating unit vector `ξ`, and `φ` is the vector state of
`ξ`. Mathlib has no unbounded self-adjoint operators and no Tomita-Takesaki theory, so the
modular data are given as a structure `ModularData`: the generator `D = log Δ` is encoded by its
bounded continuous functional calculus (a unital star algebra map from bounded continuous
functions to bounded operators, continuous for bounded pointwise convergence of sequences),
and `Δ`, `J` are characterized by the closed Tomita operator `S`, the product of `J` with the
square root of `Δ`, as in the excerpt.
-/

open Filter Topology
open scoped InnerProductSpace BoundedContinuousFunction

namespace ReaderA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Standard form and the state -/

/-- The state `φ(a) = ⟨aξ, ξ⟩` with the text's inner product (linear in the first variable),
i.e. Mathlib's `⟪ξ, a ξ⟫` (conjugate-linear in the first variable). -/
noncomputable def vecState (ξ : H) (a : H →L[ℂ] H) : ℂ := ⟪ξ, a ξ⟫_ℂ

/-- `ξ` is cyclic for `M`: `Mξ` is dense in `H`. -/
def IsCyclic (M : VonNeumannAlgebra H) (ξ : H) : Prop :=
  Dense {h : H | ∃ a ∈ M, a ξ = h}

/-- `ξ` is separating for `M`: `aξ = 0` with `a ∈ M` forces `a = 0`. -/
def IsSeparating (M : VonNeumannAlgebra H) (ξ : H) : Prop :=
  ∀ a ∈ M, a ξ = 0 → a = 0

/-- Standard form data: `ξ` is a cyclic and separating unit vector. Then `φ = vecState ξ` is a
normal state (a vector state) that is faithful (by separation). -/
def IsStandardVector (M : VonNeumannAlgebra H) (ξ : H) : Prop :=
  ‖ξ‖ = 1 ∧ IsCyclic M ξ ∧ IsSeparating M ξ

/-! ### Bounded continuous functions used in the functional calculus -/

/-- `s ↦ e^{its}`, a bounded continuous function on `ℝ`. -/
noncomputable def expIt (t : ℝ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun s => Complex.exp (((t * s : ℝ) : ℂ) * Complex.I), by fun_prop⟩ 2 (by
      intro x y
      refine (dist_le_norm_add_norm _ _).trans ?_
      simp only [ContinuousMap.coe_mk, Complex.norm_exp_ofReal_mul_I]
      norm_num)

/-- The truncation `s ↦ exp (min s N / 2)` of `s ↦ e^{s/2}`, bounded continuous on `ℝ`;
as `N → ∞` these increase pointwise to `e^{s/2}`, so `Φ (halfExpTrunc N) h → e^{D/2} h`
exactly when `h` lies in the domain of `Δ^{1/2} = e^{D/2}`. -/
noncomputable def halfExpTrunc (N : ℕ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun s : ℝ => ((Real.exp (min s (N : ℝ) / 2) : ℝ) : ℂ), by fun_prop⟩ (2 * Real.exp ((N : ℝ) / 2)) (by
      intro x y
      refine (dist_le_norm_add_norm _ _).trans ?_
      simp only [ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      have hx : Real.exp (min x (N : ℝ) / 2) ≤ Real.exp ((N : ℝ) / 2) :=
        Real.exp_le_exp.mpr (by linarith [min_le_right x (N : ℝ)])
      have hy : Real.exp (min y (N : ℝ) / 2) ≤ Real.exp ((N : ℝ) / 2) :=
        Real.exp_le_exp.mpr (by linarith [min_le_right y (N : ℝ)])
      linarith)

/-! ### Modular data -/

/-- Modular data of `(M, ξ)`.

* `Φ f = f(D)` for bounded continuous `f`, where `D = log Δ`: a unital star algebra map that is
  continuous for bounded pointwise convergence of sequences; such maps are exactly the
  bounded continuous functional calculi of self-adjoint (possibly unbounded) operators `D`.
* `J` is a conjugate-linear isometric involution of `H` (an antiunitary involution).
* `tomita`: for every `a ∈ M`, `aξ` is in the domain of `Δ^{1/2} = e^{D/2}` and
  `J Δ^{1/2} aξ = a*ξ`, written `Δ^{1/2} aξ = J a*ξ` (as `J² = 1`).
* `core`: `Mξ` is a core for `Δ^{1/2}`: every `(h, Δ^{1/2} h)` in the graph is a limit of
  `(aₙξ, Δ^{1/2} aₙξ)` with `aₙ ∈ M`. With `tomita` this says `J Δ^{1/2}` is the closure of
  `aξ ↦ a*ξ`, i.e. the closed Tomita operator `S`, whose polar decomposition determines `J`, `Δ`.
-/
structure ModularData (M : VonNeumannAlgebra H) (ξ : H) where
  Φ : (ℝ →ᵇ ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)
  Φ_seq : ∀ (f : ℕ → ℝ →ᵇ ℂ) (f₀ : ℝ →ᵇ ℂ), (∃ C : ℝ, ∀ n, ‖f n‖ ≤ C) →
    (∀ s, Tendsto (fun n => f n s) atTop (𝓝 (f₀ s))) →
    ∀ h : H, Tendsto (fun n => Φ (f n) h) atTop (𝓝 (Φ f₀ h))
  J : H ≃ₗᵢ⋆[ℂ] H
  J_invol : ∀ h, J (J h) = h
  tomita : ∀ a ∈ M,
    Tendsto (fun N : ℕ => Φ (halfExpTrunc N) (a ξ)) atTop (𝓝 (J (star a ξ)))
  core : ∀ h η : H, Tendsto (fun N : ℕ => Φ (halfExpTrunc N) h) atTop (𝓝 η) →
    ∃ a : ℕ → H →L[ℂ] H, (∀ n, a n ∈ M) ∧ Tendsto (fun n => a n ξ) atTop (𝓝 h) ∧
      Tendsto (fun n => J (star (a n) ξ)) atTop (𝓝 η)

namespace ModularData

variable {M : VonNeumannAlgebra H} {ξ : H}

/-- `U_t = e^{itD}`. -/
noncomputable def U (md : ModularData M ξ) (t : ℝ) : H →L[ℂ] H := md.Φ (expIt t)

/-- `σ_t(a) = U_t a U_{-t}`. -/
noncomputable def σ (md : ModularData M ξ) (t : ℝ) (a : H →L[ℂ] H) : H →L[ℂ] H :=
  md.U t * a * md.U (-t)

/-- The centralizer `M_φ`: fixed points of `σ` in `M`. -/
def centralizer (md : ModularData M ξ) : Set (H →L[ℂ] H) :=
  {a | a ∈ M ∧ ∀ t, md.σ t a = a}

/-- `h` has `D`-spectral support in `[a, b]`: `f(D) h = 0` for every bounded continuous `f`
vanishing on `[a, b]` (equivalently `E_D(ℝ \ [a, b]) h = 0`). -/
def SpectralSupportIn (md : ModularData M ξ) (h : H) (a b : ℝ) : Prop :=
  ∀ f : ℝ →ᵇ ℂ, (∀ s ∈ Set.Icc a b, f s = 0) → md.Φ f h = 0

end ModularData

/-- `M_φ = ℂ1`. -/
def CentralizerIsScalars {M : VonNeumannAlgebra H} {ξ : H} (md : ModularData M ξ) : Prop :=
  md.centralizer = Set.range (fun c : ℂ => c • (1 : H →L[ℂ] H))

/-! ### The mean `m` -/

/-- `∫ F dμ_k` for `μ_k` the uniform probability on `[-k, k]`, i.e. `(2k)⁻¹ ∫_{-k}^{k} F`.
(At `k = 0` this reads `0`; a free ultrafilter ignores that single index.) -/
noncomputable def intervalAverage (k : ℕ) (F : ℝ → ℝ) : ℝ :=
  (2 * (k : ℝ))⁻¹ * ∫ t in (-(k : ℝ))..(k : ℝ), F t

/-- `m_t F(t) = L`: the `ω`-limit of the interval averages is `L` (a relation, so no junk
`lim`; for bounded continuous `F` the averages are bounded and the `ω`-limit exists and is
unique). -/
def IsMeanValue (ω : Ultrafilter ℕ) (F : ℝ → ℝ) (L : ℝ) : Prop :=
  Tendsto (fun k => intervalAverage k F) (ω : Filter ℕ) (𝓝 L)

/-! ### Predual norms and actions -/

/-- `‖ψₙ‖_{M_*} → 0` for functionals `ψₙ` on `M`, written as uniform convergence to `0` on the
unit ball of `M` (the predual norm is the supremum over that ball). -/
def PredualNormTendstoZero (M : VonNeumannAlgebra H) (ψ : ℕ → (H →L[ℂ] H) → ℂ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ a ∈ M, ‖a‖ ≤ 1 → ‖ψ n a‖ ≤ ε

/-- The functional `φw - e^s wφ`, with `(φw)(x) = φ(wx)` and `(wφ)(x) = φ(xw)`. -/
noncomputable def twistedCommutatorFunctional (ξ : H) (s : ℝ) (w : H →L[ℂ] H)
    (x : H →L[ℂ] H) : ℂ :=
  vecState ξ (w * x) - (Real.exp s : ℂ) * vecState ξ (x * w)

/-- A continuous `φ`-preserving action `b : ℝ ↷ M`. Each `b s` is given on `M` (its values
off `M` are never used): it maps `M` to `M`, is linear, multiplicative and star preserving;
`b 0 = id` and `b (s + t) = b s ∘ b t` on `M` (so each `b s` is a star automorphism of `M`
with inverse `b (-s)`); `φ ∘ b s = φ`; continuity is in Haagerup's `u`-topology: for every
normal functional `ψ`, `s ↦ ψ ∘ b s` is norm continuous. It is enough to ask this for the vector
functionals `x ↦ ⟪η, x ζ⟫`, whose finite sums are norm dense in `M_*`. -/
structure PreservingFlow (M : VonNeumannAlgebra H) (ξ : H) where
  b : ℝ → (H →L[ℂ] H) → (H →L[ℂ] H)
  mapsTo : ∀ s, ∀ a ∈ M, b s a ∈ M
  map_add : ∀ s, ∀ a ∈ M, ∀ c ∈ M, b s (a + c) = b s a + b s c
  map_smul : ∀ s (z : ℂ), ∀ a ∈ M, b s (z • a) = z • b s a
  map_mul : ∀ s, ∀ a ∈ M, ∀ c ∈ M, b s (a * c) = b s a * b s c
  map_star : ∀ s, ∀ a ∈ M, b s (star a) = star (b s a)
  map_zero_time : ∀ a ∈ M, b 0 a = a
  map_add_time : ∀ s t, ∀ a ∈ M, b (s + t) a = b s (b t a)
  preserves : ∀ s, ∀ a ∈ M, vecState ξ (b s a) = vecState ξ a
  u_continuous : ∀ η ζ : H, ∀ s₀ : ℝ, ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, |s - s₀| < δ →
    ∀ a ∈ M, ‖a‖ ≤ 1 → ‖⟪η, b s a ζ⟫_ℂ - ⟪η, b s₀ a ζ⟫_ℂ‖ ≤ ε

/-! ### Bicentralizer, factors, type `III₁` (not defined in the excerpt; standard notions) -/

/-- `BC(M, φ)`: the `x ∈ M` with `x wₙ - wₙ x → 0` strongly for every uniformly bounded
sequence `(wₙ)` in `M` with `‖φ wₙ - wₙ φ‖ → 0` (the asymptotic centralizer). -/
def bicentralizer (M : VonNeumannAlgebra H) (ξ : H) : Set (H →L[ℂ] H) :=
  {x | x ∈ M ∧ ∀ w : ℕ → H →L[ℂ] H, (∀ n, w n ∈ M) → (∃ C : ℝ, ∀ n, ‖w n‖ ≤ C) →
    PredualNormTendstoZero M (fun n => twistedCommutatorFunctional ξ 0 (w n)) →
    ∀ h : H, Tendsto (fun n => (x * w n - w n * x) h) atTop (𝓝 0)}

/-- `M` is a factor: its center is `ℂ1`. -/
def IsFactor (M : VonNeumannAlgebra H) : Prop :=
  ∀ z ∈ M, (∀ a ∈ M, z * a = a * z) → ∃ c : ℂ, z = c • (1 : H →L[ℂ] H)

/-- Type `III₁` via Connes' invariant `S(M) = ⋂_φ Sp(Δ_φ) = [0, ∞)`, the intersection over
faithful normal states. In standard form these are the vector states of cyclic separating unit
vectors `η`, and `Sp(Δ_η) = [0, ∞)` means `Sp(D_η) = ℝ`: every `λ` is in the spectrum, i.e.
`f(D_η) ≠ 0` whenever `f(λ) ≠ 0`. -/
def IsTypeIIIOne (M : VonNeumannAlgebra H) : Prop :=
  ∀ η : H, IsStandardVector M η → ∀ md : ModularData M η, ∀ l : ℝ, ∀ f : ℝ →ᵇ ℂ,
    f l ≠ 0 → md.Φ f ≠ 0

/-! ### The claims -/

/-- Theorem rec:bounded (bounded recovery). -/
theorem reading_bounded_recovery (M : VonNeumannAlgebra H) (ξ : H)
    (hξ : IsStandardVector M ξ) (md : ModularData M ξ) (herg : CentralizerIsScalars md)
    (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ) ≤ Filter.cofinite)
    (T : H →L[ℂ] H) (s : ℝ) (δ : ℕ → ℝ) (hδpos : ∀ n, 0 < δ n)
    (hδ : Tendsto δ atTop (𝓝 0)) (h : ℕ → H) (hunit : ∀ n, ‖h n‖ = 1)
    (hsupp : ∀ n, md.SpectralSupportIn (h n) (s - δ n) (s + δ n))
    (hpos : ∃ a : ℕ → ℝ, (∀ n, IsMeanValue ω (fun t => ‖T (md.U t (h n))‖ ^ 2) (a n)) ∧
      ∃ ε > 0, ∃ᶠ n in atTop, ε ≤ a n) :
    ∃ (nj : ℕ → ℕ) (v : ℕ → H →L[ℂ] H) (Cstar η : ℝ), StrictMono nj ∧ 0 < η ∧
      ∀ j, v j ∈ M ∧ ‖v j‖ ≤ Cstar ∧ η ≤ ‖T (v j ξ)‖ ∧
        md.SpectralSupportIn (v j ξ) (s - 4 * δ (nj j)) (s + 4 * δ (nj j)) := sorry

/-- Theorem thm:rigidity (spectral intertwining rigidity). -/
theorem reading_rigidity (M : VonNeumannAlgebra H) (ξ : H)
    (hξ : IsStandardVector M ξ) (md : ModularData M ξ) (herg : CentralizerIsScalars md)
    (b : PreservingFlow M ξ)
    (hflow : ∀ s : ℝ, ∀ w : ℕ → H →L[ℂ] H, (∀ n, w n ∈ M) → (∃ C : ℝ, ∀ n, ‖w n‖ ≤ C) →
      ∀ a ∈ M,
        PredualNormTendstoZero M (fun n => twistedCommutatorFunctional ξ s (w n)) →
        ∀ x : H, Tendsto (fun n => (w n * a - b.b s a * w n) x) atTop (𝓝 0)) :
    ∀ s : ℝ, ∀ a ∈ M, b.b s a = a := sorry

/-- Theorem thm:main (Theorem 1.1): for a type `III₁` factor with separable predual (here:
`H` separable, `M` in standard form on `H`) and any faithful normal state `φ` (here: the
vector state of a cyclic separating unit vector `ξ`), `BC(M, φ) = ℂ1`. -/
theorem reading_thm_main [TopologicalSpace.SeparableSpace H] (M : VonNeumannAlgebra H)
    (ξ : H) (hξ : IsStandardVector M ξ) (hfac : IsFactor M) (hIII : IsTypeIIIOne M) :
    bicentralizer M ξ = Set.range (fun c : ℂ => c • (1 : H →L[ℂ] H)) := sorry

end ReaderA

/-
Ambiguities and choices (reader A).

1. Representation. `M : VonNeumannAlgebra H` (a star subalgebra of `H →L[ℂ] H` equal to its
   double commutant) on a complex Hilbert space `H`. The text's `H = L²(M)`, `ξ = φ^{1/2}` is
   replaced by an arbitrary representation with a cyclic (`Mξ` dense) and separating
   (`aξ = 0 → a = 0` on `M`) unit vector `ξ`; such a representation is standard and unique up to
   unitary equivalence, and every faithful normal state arises this way. The state is
   `φ(a) = ⟨aξ, ξ⟩` (text convention, linear in the first variable), i.e. Mathlib's `⟪ξ, aξ⟫`.
   Normal: automatic (vector state). Faithful: from separating, since `φ(a*a) = ‖aξ‖²`.
2. `D = log Δ` and its functional calculus. `D` is represented only through `Φ f = f(D)` for
   `f` bounded continuous: `Φ` is a unital star algebra hom `(ℝ →ᵇ ℂ) → B(H)` continuous for
   bounded pointwise convergence of sequences (strongly). Such `Φ` correspond exactly to
   self-adjoint `D` (the condition makes `Φ` extend to bounded Borel functions, giving the
   spectral measure `E_D`). `U_t = Φ(s ↦ e^{its})`; strong continuity of `t ↦ U_t` follows from
   `Φ_seq`. `Δ^{1/2} = e^{D/2}` is unbounded: "h ∈ Dom(Δ^{1/2}) and Δ^{1/2} h = η" is written as
   `Φ(halfExpTrunc N) h → η`, `halfExpTrunc N (s) = exp (min s N / 2)` (bounded continuous,
   increasing to `e^{s/2}`); by dominated and monotone convergence this is exactly domain
   membership plus the value.
3. `Δ` and `J`. `J` is a conjugate-linear isometric equivalence (`H ≃ₗᵢ⋆[ℂ] H`) with `J² = 1`.
   Tomita relation `S(aξ) = a*ξ = JΔ^{1/2}aξ` is `Δ^{1/2}aξ = J a*ξ` for `a ∈ M`, and "closed
   Tomita operator S = JΔ^{1/2}" is the core condition (`Mξ` a core for `Δ^{1/2}`), which makes
   `JΔ^{1/2}` the closure of `aξ ↦ a*ξ`; polar decomposition of that closed operator then
   determines `Δ = S*S` and `J` uniquely. The relations (eq:modular-identities) are consequences,
   not hypotheses. `ModularData M ξ` is a structure; the theorems take any element of it (by
   Tomita-Takesaki such data exist and are unique, so nothing is vacuous).
4. `σ_t(a) = U_t a U_{-t}` as a product of bounded operators; `M_φ = {a ∈ M | ∀ t, σ_t a = a}`;
   `M_φ = ℂ1` is stated as set equality with `{c • 1}`.
5. "`D`-spectral support in `[a, b]`": `f(D) h = 0` for every bounded continuous `f` vanishing on
   `[a, b]`, equivalent to `E_D(ℝ \ [a, b]) h = 0`.
6. The mean. `ω : Ultrafilter ℕ` with `ω ≤ cofinite` (free). `∫ f dμ_k` is
   `(2k)⁻¹ ∫_{-k}^{k} f`; at `k = 0` (degenerate interval) the formula reads `0`, irrelevant since
   `ω` is free. Only bounded continuous integrands occur (`t ↦ ‖T U_t h‖²` is continuous by strong
   continuity of `U` and bounded by `‖T‖²`), so the interval integrals are genuine. The mean is
   written as a relation `IsMeanValue ω F L` (`ω`-limit of the averages equals `L`) instead of
   `limUnder`; for bounded `F` that limit exists and is unique. The text calls it "the fixed mean
   of mod:average"; that label is not in the excerpt, and I take the mean defined in the
   excerpt's lines on `m`.
7. "`limsup_n m_t ‖TU_th_n‖² > 0`": there is a sequence `a` with `a n = m_t ‖TU_th_n‖²` (unique)
   and some `ε > 0` with `ε ≤ a n` for infinitely many `n`. Since `0 ≤ a n ≤ ‖T‖²`, this is
   exactly `limsup > 0`, with no junk limsup.
8. Bounded recovery conclusion, quantifiers as printed: a strictly increasing `n_j`, `v_j ∈ M`,
   real `C_*` (finite by being real) and `η > 0` with, for every `j`, `‖v_j‖ ≤ C_*`,
   `‖T v_j ξ‖ ≥ η`, and `v_j ξ` with spectral support in `[s - 4δ_{n_j}, s + 4δ_{n_j}]`.
   `δ_n > 0` for all `n` and `δ_n → 0`.
9. Rigidity. The action `b` is a family of maps on `B(H)` constrained only on `M` (linear,
   multiplicative, star, `b_0 = id`, group law, `φ ∘ b_s = φ`); together these make each `b_s` a
   star automorphism of `M`. "Continuous" = `u`-continuous (Haagerup's `u`-topology on `Aut(M)`,
   pointwise norm convergence on `M_*`), stated with vector functionals `x ↦ ⟪η, xζ⟫`; since
   each `b_s` is isometric, continuity for these passes to their norm closure, which is `M_*`.
   `‖φw - e^s wφ‖_{M_*}` with `(φw)(x) = φ(wx)` and `(wφ)(x) = φ(xw)`, and "→ 0" written as
   uniform convergence to `0` on the unit ball of `M` (no `sSup`). "Strongly" = in the strong
   operator topology, pointwise on every vector. Hypothesis quantifiers: every real `s`, every
   uniformly bounded sequence in `M`, every `a ∈ M`. Conclusion: `b_s a = a` for all `s`,
   `a ∈ M`.
10. Theorem 1.1. The excerpt does not define `BC(M, φ)` or type `III₁`, so I use the standard
    definitions, flagged as not from the excerpt. `BC(M, φ)`: elements `x ∈ M` with
    `x wₙ - wₙ x → 0` strongly for all uniformly bounded `(wₙ)` in `M` with
    `‖φ wₙ - wₙ φ‖ → 0` (strong equals sigma-strong on bounded sequences); this is the `s = 0`
    case of the functional above. Factor: center `ℂ1`. Type `III₁`: Connes' `S(M) = [0, ∞)`
    with `S(M)` the intersection of `Sp(Δ_φ)` over faithful normal states (for sigma-finite
    factors this agrees with the definition via weights; a reading choice), which in standard
    form says: for every cyclic separating unit vector `η` and its modular data, the spectrum of
    `D_η` is all of `ℝ`. Separable predual: `H` separable (in standard form `M_*` is separable
    iff `H = L²(M)` is). Every faithful normal state is the vector state of some cyclic
    separating unit vector in standard form, so quantifying over `ξ` covers "any faithful normal
    state". `BC(M, φ) = ℂ1` is set equality.
11. The theorems do not assume anything about `H` beyond being a complex Hilbert space, except
    separability in Theorem 1.1.
-/

end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)

open Filter Topology
open scoped ComplexConjugate

namespace ReaderB

/-! Blind reading B of O135: bounded recovery for modular spectral averages.
See the comment block at the end of the file for every choice. -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Bounded continuous scalar function (`fcal` below is only constrained on these). -/
def IsBC (f : ℝ → ℂ) : Prop := Continuous f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

/-- `φ(a) = ⟨aξ, ξ⟩` in the text's convention (linear in the first variable); Mathlib's `inner`
is linear in the second variable, so this is `inner ℂ ξ (a ξ)`. -/
noncomputable def phi (ξ : H) (a : H →L[ℂ] H) : ℂ := inner ℂ ξ (a ξ)

/-- `ξ` is cyclic for `M`: `Mξ` is dense. -/
def IsCyclic (M : VonNeumannAlgebra H) (ξ : H) : Prop :=
  Dense {h : H | ∃ a ∈ M, h = a ξ}

/-- `ξ` is separating for `M`: `aξ = 0`, `a ∈ M` forces `a = 0`. -/
def IsSeparating (M : VonNeumannAlgebra H) (ξ : H) : Prop :=
  ∀ a ∈ M, a ξ = 0 → a = 0

/-- A state `ψ` on `M` is faithful: `ψ(a*a) = 0` forces `a = 0`. -/
def IsFaithful (M : VonNeumannAlgebra H) (ψ : (H →L[ℂ] H) → ℂ) : Prop :=
  ∀ a ∈ M, ψ (star a * a) = 0 → a = 0

/-- Normal functional on `M ⊆ B(H)` (σ-weak continuity): `ψ(a) = ∑ₙ ⟨a xₙ, yₙ⟩` with
`∑ ‖xₙ‖², ∑ ‖yₙ‖² < ∞` (text convention, linear in `a x`, i.e. `inner ℂ yₙ (a xₙ)`). -/
def IsNormalFunctional (ψ : (H →L[ℂ] H) → ℂ) : Prop :=
  ∃ x y : ℕ → H, Summable (fun n => ‖x n‖ ^ 2) ∧ Summable (fun n => ‖y n‖ ^ 2) ∧
    ∀ a, HasSum (fun n => inner ℂ (y n) (a (x n))) (ψ a)

/-- Bounded continuous truncations of `e^{x/2}`: `x ↦ e^{x/2}/(1 + e^x/(n+1))`, increasing in `n`
to `e^{x/2}`. -/
noncomputable def expHalfTrunc (n : ℕ) (x : ℝ) : ℂ :=
  ((Real.exp (x / 2) / (1 + Real.exp x / ((n : ℝ) + 1)) : ℝ) : ℂ)

/-- Data representing `D = log Δ` and `J` for the standard form `(M, ξ)`.
`D` is represented by its bounded functional calculus `fcal f = f(D)` for bounded continuous
`f : ℝ → ℂ` (a normal unital star-homomorphism: strongly continuous under bounded pointwise
convergence), equivalently by its spectral measure. `fcal` is an arbitrary operator on
other functions and is never used there.
`Δ^{1/2} = e^{D/2}` is then read through the truncations `expHalfTrunc`. `J` is an antiunitary
involution. The Tomita operator `S` is the closure of `aξ ↦ a*ξ` (`a ∈ M`), and
the polar decomposition `S = J Δ^{1/2}` is the equality of graphs below. -/
structure IsModular (M : VonNeumannAlgebra H) (ξ : H) (J : H →ₛₗᵢ[starRingEnd ℂ] H)
    (fcal : (ℝ → ℂ) → (H →L[ℂ] H)) : Prop where
  fcal_one : fcal (fun _ => 1) = 1
  fcal_add : ∀ f g, IsBC f → IsBC g → fcal (f + g) = fcal f + fcal g
  fcal_smul : ∀ (c : ℂ) f, IsBC f → fcal (c • f) = c • fcal f
  fcal_mul : ∀ f g, IsBC f → IsBC g → fcal (f * g) = fcal f * fcal g
  fcal_star : ∀ f, IsBC f → fcal (fun x => conj (f x)) = star (fcal f)
  fcal_normal : ∀ (f : ℕ → ℝ → ℂ) (F : ℝ → ℂ) (C : ℝ), (∀ n, IsBC (f n)) → IsBC F →
    (∀ n x, ‖f n x‖ ≤ C) → (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (F x))) →
    ∀ h, Tendsto (fun n => fcal (f n) h) atTop (𝓝 (fcal F h))
  J_invol : ∀ h, J (J h) = h
  /-- `aξ ∈ Dom Δ^{1/2}` and `Δ^{1/2} aξ = J a*ξ` (from `S(aξ) = a*ξ = J Δ^{1/2} aξ`). -/
  tomita_sub : ∀ a ∈ M,
    Tendsto (fun n => fcal (expHalfTrunc n) (a ξ)) atTop (𝓝 (J ((star a) ξ)))
  /-- `Mξ` is a core: every graph point `(h, Δ^{1/2}h)` is a limit of `(aₙξ, J aₙ*ξ)`. -/
  tomita_core : ∀ h w : H,
    Tendsto (fun n => fcal (expHalfTrunc n) h) atTop (𝓝 w) →
    ∃ a : ℕ → H →L[ℂ] H, (∀ n, a n ∈ M) ∧
      Tendsto (fun n => a n ξ) atTop (𝓝 h) ∧
      Tendsto (fun n => J ((star (a n)) ξ)) atTop (𝓝 w)

/-- `U_t = e^{itD} = fcal (x ↦ e^{itx})`. -/
noncomputable def Ut (fcal : (ℝ → ℂ) → (H →L[ℂ] H)) (t : ℝ) : H →L[ℂ] H :=
  fcal (fun x => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))

/-- `σ_t(a) = U_t a U_{-t}`. -/
noncomputable def sigma (fcal : (ℝ → ℂ) → (H →L[ℂ] H)) (t : ℝ) (a : H →L[ℂ] H) : H →L[ℂ] H :=
  Ut fcal t * a * Ut fcal (-t)

/-- The centralizer `M_φ`: elements of `M` fixed by every `σ_t`. -/
def centralizer (M : VonNeumannAlgebra H) (fcal : (ℝ → ℂ) → (H →L[ℂ] H)) :
    Set (H →L[ℂ] H) :=
  {a | a ∈ M ∧ ∀ t : ℝ, sigma fcal t a = a}

/-- The hypothesis `M_φ = ℂ1`. -/
def ScalarCentralizer (M : VonNeumannAlgebra H) (fcal : (ℝ → ℂ) → (H →L[ℂ] H)) : Prop :=
  centralizer M fcal = Set.range (fun c : ℂ => c • (1 : H →L[ℂ] H))

/-- `h` has `D`-spectral support in `[a, b]`: `f(D) h = 0` for every bounded continuous `f`
vanishing on `[a, b]`. -/
def SpectralSupportIn (fcal : (ℝ → ℂ) → (H →L[ℂ] H)) (h : H) (a b : ℝ) : Prop :=
  ∀ f, IsBC f → (∀ x ∈ Set.Icc a b, f x = 0) → fcal f h = 0

/-- `L = m_t f(t) = lim_{k → ω} (1/2k) ∫_{-k}^{k} f` for a bounded continuous real `f`, where
`ω` is the ultrafilter. Stated as a predicate so that no junk limit is chosen. -/
def IsMeanValue (ω : Ultrafilter ℕ) (f : ℝ → ℝ) (L : ℝ) : Prop :=
  Continuous f ∧ (∃ C : ℝ, ∀ t, |f t| ≤ C) ∧
    Tendsto (fun k : ℕ => (1 / (2 * (k : ℝ))) * ∫ t in (-(k : ℝ))..(k : ℝ), f t)
      (ω : Filter ℕ) (𝓝 L)

/-- Theorem rec:bounded (bounded recovery). -/
theorem readingRecBounded (M : VonNeumannAlgebra H) (ξ : H) (hξ : ‖ξ‖ = 1)
    (hcyc : IsCyclic M ξ) (hsep : IsSeparating M ξ)
    (hfaith : IsFaithful M (phi ξ)) (hnormal : IsNormalFunctional (phi ξ))
    (J : H →ₛₗᵢ[starRingEnd ℂ] H) (fcal : (ℝ → ℂ) → (H →L[ℂ] H))
    (hmod : IsModular M ξ J fcal) (hcent : ScalarCentralizer M fcal)
    (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ) ≤ Filter.cofinite)
    (T : H →L[ℂ] H) (s : ℝ) (δ : ℕ → ℝ) (hδpos : ∀ n, 0 < δ n)
    (hδ : Tendsto δ atTop (𝓝 0)) (h : ℕ → H) (hunit : ∀ n, ‖h n‖ = 1)
    (hsupp : ∀ n, SpectralSupportIn fcal (h n) (s - δ n) (s + δ n))
    (L : ℕ → ℝ)
    (hL : ∀ n, IsMeanValue ω (fun t => ‖T (Ut fcal t (h n))‖ ^ 2) (L n))
    (hpos : ∃ c : ℝ, 0 < c ∧ ∃ᶠ n in atTop, c ≤ L n) :
    ∃ (nj : ℕ → ℕ) (_ : StrictMono nj) (v : ℕ → H →L[ℂ] H) (Cs η : ℝ), 0 < η ∧
      ∀ j, v j ∈ M ∧ ‖v j‖ ≤ Cs ∧ η ≤ ‖T (v j ξ)‖ ∧
        SpectralSupportIn fcal (v j ξ) (s - 4 * δ (nj j)) (s + 4 * δ (nj j)) := sorry

/-- Normal functionals on `M`, i.e. the predual `M_*`, as functions on the subtype `M`. -/
def IsPredualElt (M : VonNeumannAlgebra H) (ψ : M → ℂ) : Prop :=
  ∃ x y : ℕ → H, Summable (fun n => ‖x n‖ ^ 2) ∧ Summable (fun n => ‖y n‖ ^ 2) ∧
    ∀ a : M, HasSum (fun n => inner ℂ (y n) ((a : H →L[ℂ] H) (x n))) (ψ a)

/-- `‖ψ_n‖_{M_*} → 0`, where the predual norm is `sup_{a ∈ M, ‖a‖ ≤ 1} |ψ_n(a)|`;
written without `sSup`. -/
def PredualNormToZero (M : VonNeumannAlgebra H) (ψ : ℕ → M → ℂ) : Prop :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ a : M, ‖(a : H →L[ℂ] H)‖ ≤ 1 → ‖ψ n a‖ ≤ ε

/-- Theorem thm:rigidity (spectral intertwining rigidity). `b t` is the automorphism `b_t`. -/
theorem readingRigidity (M : VonNeumannAlgebra H) (ξ : H) (hξ : ‖ξ‖ = 1)
    (hcyc : IsCyclic M ξ) (hsep : IsSeparating M ξ)
    (hfaith : IsFaithful M (phi ξ)) (hnormal : IsNormalFunctional (phi ξ))
    (J : H →ₛₗᵢ[starRingEnd ℂ] H) (fcal : (ℝ → ℂ) → (H →L[ℂ] H))
    (hmod : IsModular M ξ J fcal) (hcent : ScalarCentralizer M fcal)
    (b : ℝ → (M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra))
    (hb0 : ∀ a, b 0 a = a)
    (hbadd : ∀ s t a, b (s + t) a = b s (b t a))
    (hbphi : ∀ t (a : M), phi ξ ((b t a : M) : H →L[ℂ] H) = phi ξ (a : H →L[ℂ] H))
    (hbcont : ∀ ψ : M → ℂ, IsPredualElt M ψ → ∀ t₀ : ℝ, ∀ ε > 0, ∃ η > 0, ∀ t : ℝ,
      |t - t₀| < η → ∀ a : M, ‖(a : H →L[ℂ] H)‖ ≤ 1 → ‖ψ (b t a) - ψ (b t₀ a)‖ ≤ ε)
    (hflow : ∀ s : ℝ, ∀ w : ℕ → M, (∃ C : ℝ, ∀ n, ‖(w n : H →L[ℂ] H)‖ ≤ C) →
      PredualNormToZero M (fun n a =>
        phi ξ ((w n : H →L[ℂ] H) * (a : H →L[ℂ] H)) -
          (Real.exp s : ℂ) * phi ξ ((a : H →L[ℂ] H) * (w n : H →L[ℂ] H))) →
      ∀ a : M, ∀ x : H, Tendsto (fun n => ((w n : H →L[ℂ] H) * (a : H →L[ℂ] H) -
        ((b s a : M) : H →L[ℂ] H) * (w n : H →L[ℂ] H)) x) atTop (𝓝 0)) :
    ∀ s : ℝ, ∀ a : M, b s a = a := sorry

/-
AMBIGUITIES AND CHOICES (bicentral).
* Hilbert space `H`: complex, complete. `M : VonNeumannAlgebra H` (Mathlib: a star subalgebra of
  `H →L[ℂ] H` equal to its double commutant). `ξ` a unit vector, cyclic (`Mξ` dense), separating
  (`aξ = 0 → a = 0` in `M`). The state is `φ(a) = ⟨aξ, ξ⟩` in the text's convention
  (linear in the first variable), i.e. `inner ℂ ξ (a ξ)` in Mathlib's convention. `φ` is defined
  on all of `H →L[ℂ] H`, only used on `M`. Faithful (`φ(a*a) = 0 → a = 0`, `a ∈ M`) and normal
  (σ-weak: `∑ ⟨a xₙ, yₙ⟩` with square summable families) are included as redundant hypotheses
  (true for a vector state of a cyclic separating vector); they are the stated "faithful normal
  state". The text takes `H = L²(M)`, `ξ = φ^{1/2}`; here the standard form is any cyclic separating
  `ξ` (all such give a faithful normal state, and every faithful normal state arises so).
* D, Δ, J: Mathlib has no unbounded self-adjoint operators. `D` is represented by its bounded
  continuous functional calculus `fcal : (ℝ → ℂ) → B(H)` (values outside bounded continuous
  functions are arbitrary and never constrained or used): a unital, linear, multiplicative,
  star-preserving map on bounded continuous functions, strongly continuous under uniformly bounded
  pointwise convergent sequences. I believe this is equivalent to a projection-valued measure,
  hence to a self-adjoint `D`; `U_t = fcal (e^{itx})`, so `U` is a strongly continuous unitary group.
  Characterization of `Δ` and `J` from `(M, ξ)`: `J` an antiunitary involution
  (`H →ₛₗᵢ[conj] H` with `J(Jh) = h`; surjectivity follows from the involution), and `Δ^{1/2} = e^{D/2}`
  with `S = JΔ^{1/2}` the closure of `aξ ↦ a*ξ`. "h ∈ Dom e^{D/2} with value w" is
  "`fcal (e^{x/2}/(1+e^x/(n+1))) h → w`" (monotone truncations: converges iff `h` is in the domain, then to
  `e^{D/2} h`). `tomita_sub` is `Mξ ⊆ Dom` with `Δ^{1/2}aξ = J a*ξ`; `tomita_core` says `Mξ` is a core,
  so the graph of `JΔ^{1/2}` is the closure of the graph of `aξ ↦ a*ξ`, giving uniqueness
  by polar decomposition. The identities `U_t aξ = σ_t(a)ξ` etc. are consequences and are not assumed.
* σ_t(a) = U_t a U_{-t} on all of `B(H)`; `M_φ` = elements of `M` fixed by all `σ_t`;
  `M_φ = ℂ1` is set equality with `{c • 1}`.
* Spectral support in `[a,b]`: `f(D)h = 0` for all bounded continuous `f` vanishing on `[a,b]`
  (closed interval `Set.Icc`).
* Mean `m`: `ω` a free ultrafilter (`ω ≤ cofinite`). `m_t f = lim_{k→ω} (1/2k)∫_{-k}^{k} f` is
  stated as the predicate `IsMeanValue ω f L` (`Tendsto` along `ω`), never as a `limUnder`; it
  includes continuity and boundedness, so the integral is of an integrable function and the limit
  exists in ℝ for such `f` and is unique. At `k = 0` the expression is junk `0` but `{0} ∉ ω`.
  In the recovery theorem, `L n` is the mean of `t ↦ ‖T U_t hₙ‖²` (continuous and bounded by `‖T‖²` as
  `U_t` strongly continuous and unitary) given as a hypothesis (the hypothesis `hL` is satisfiable since
  the mean exists, so the theorem is the printed one).
* `limsup_{n} Lₙ > 0` is written as `∃ c > 0, ∃ᶠ n, c ≤ Lₙ` (equivalent for the bounded sequence `Lₙ ≤ ‖T‖²`),
  avoiding `limsup` in ℝ.
* Quantifiers of rec:bounded as printed: for fixed `T`, `s`, `δₙ > 0 → 0`, unit `hₙ` with
  support in `[s-δₙ, s+δₙ]`, then there exist a strictly increasing subsequence `nj`, `v_j ∈ M`, real
  `C_* < ∞` (a real number, so `Cs`), `η > 0` such that for all `j`: `‖v_j‖ ≤ Cs`, `‖T v_j ξ‖ ≥ η`,
  `v_j ξ` supported in `[s-4δ_{n_j}, s+4δ_{n_j}]`. `Cs` need not be nonnegative a priori (forced by `v j ≠ 0`).
* thm:rigidity: stated. `b : ℝ → (M ≃⋆ₐ[ℂ] M)` (on `M.toStarSubalgebra`) with `b_0 = id` (written
  `hb0 : ∀ a, b 0 a = a`), group law, φ-preserving, u-continuous: for every `ψ ∈ M_*` and `t₀`,
  `‖ψ∘b_t - ψ∘b_{t₀}‖_{M*} → 0` as `t → t₀` (the u-topology on `Aut M` is the point-norm topology on `M_*`;
  my reading of "u-continuous"). The predual norm of `φ w - e^s wφ` (with `(φw)(a) = φ(wa)`,
  `(wφ)(a) = φ(aw)`, my choice of reading) is the sup over the unit ball of `M`,
  `→ 0` expressed with `PredualNormToZero`. "Strongly" is pointwise convergence on every vector.
  `M_φ = ℂ1` is `ScalarCentralizer`.
* Theorem 1.1 (type III₁ factor with separable predual: BC(M,φ) = ℂ1) is NOT stated: the excerpt
  defines neither type III₁ (needs the Connes spectrum / invariant `S(M)`, or the classification of
  factors by traces) nor the bicentralizer `BC(M,φ)`, nor separability of the predual in a form
  Mathlib could state; I will not invent these definitions.
* Junk avoided: no `limUnder`, `sSup`, Bochner integral of non integrable functions (integrands
  continuous and bounded), `Classical.choose`, nor division by zero except the irrelevant `k = 0` term.
-/

end ReaderB

end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)

/-!
Blind reading C of O135, "Bounded recovery for modular spectral averages".
Source used: bicentral/sources/bicentral.tex only.

Setting: a von Neumann algebra M on a complex Hilbert space H, with a standard
form (H, xi) of a faithful normal state phi. Theorems: bounded recovery
(rec:bounded), spectral intertwining rigidity (thm:rigidity). Theorem 1.1 is
not written, see the comment block at the end.
-/

open Filter Topology MeasureTheory Set

namespace ReaderC

noncomputable section

section Setup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Commutant of a set of bounded operators. -/
def commutant (S : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) :=
  {T | ∀ s ∈ S, T * s = s * T}

/-- A von Neumann algebra on H, as a set of bounded operators: a unital
*-subalgebra equal to its bicommutant (von Neumann's bicommutant theorem is
used as the definition). -/
structure IsVonNeumann (M : Set (H →L[ℂ] H)) : Prop where
  one_mem : (1 : H →L[ℂ] H) ∈ M
  add_mem : ∀ a b, a ∈ M → b ∈ M → a + b ∈ M
  mul_mem : ∀ a b, a ∈ M → b ∈ M → a * b ∈ M
  smul_mem : ∀ (c : ℂ) a, a ∈ M → c • a ∈ M
  star_mem : ∀ a, a ∈ M → star a ∈ M
  bicomm : M = commutant (commutant M)

/-- Bounded continuous scalar function on ℝ. -/
def IsBddCont (f : ℝ → ℂ) : Prop :=
  Continuous f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

/-- The function x ↦ e^{itx}, bounded continuous on ℝ for each real t. -/
def expCalc (t : ℝ) : ℝ → ℂ :=
  fun x => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))

/-- U_t = e^{itD}, computed from a bounded functional calculus F of D. -/
def Ufun {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : (ℝ → ℂ) → (H →L[ℂ] H)) (t : ℝ) : H →L[ℂ] H :=
  F (expCalc t)

/-- Standard form data (M, xi, D, J, Delta^{1/2}) for the faithful normal state
phi(a) = inner xi (a xi). The modular operator Delta is not an element of
Mathlib, so D = log Delta is represented only through its bounded functional
calculus Fcal, and Delta^{1/2} only through its graph Dsq. -/
structure StdForm (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  M : Set (H →L[ℂ] H)
  isVN : IsVonNeumann M
  ξ : H
  /-- xi is cyclic for M: the vectors a xi, a in M, are dense. -/
  cyclic : Dense ((fun a : H →L[ℂ] H => a ξ) '' M)
  /-- xi is separating for M: a xi = 0 with a in M forces a = 0. -/
  separating : ∀ a ∈ M, a ξ = 0 → a = 0
  /-- Bounded functional calculus f ↦ f(D) for bounded continuous f. -/
  Fcal : (ℝ → ℂ) → (H →L[ℂ] H)
  Fcal_one : Fcal (fun _ => 1) = 1
  Fcal_add : ∀ f g, IsBddCont f → IsBddCont g →
    Fcal (fun x => f x + g x) = Fcal f + Fcal g
  Fcal_mul : ∀ f g, IsBddCont f → IsBddCont g →
    Fcal (fun x => f x * g x) = Fcal f * Fcal g
  Fcal_star : ∀ f, IsBddCont f →
    Fcal (fun x => (starRingEnd ℂ) (f x)) = star (Fcal f)
  /-- Modular conjugation J, an antiunitary involution. -/
  J : H → H
  J_add : ∀ x y, J (x + y) = J x + J y
  J_smul : ∀ (c : ℂ) x, J (c • x) = (starRingEnd ℂ c) • J x
  J_inner : ∀ x y, inner ℂ (J x) (J y) = inner ℂ y x
  J_invol : ∀ x, J (J x) = x
  /-- Graph of Delta^{1/2}. Positivity and self-adjointness of this operator
  are NOT encoded (Mathlib has no unbounded operators). -/
  Dsq : Set (H × H)
  /-- Tomita relation: the closed operator S = J Delta^{1/2} is the closure of
  a xi ↦ a* xi on M xi, i.e. its graph is the closure of the set below. -/
  tomita : closure {p : H × H | ∃ a ∈ M, p = (a ξ, (star a) ξ)} =
    {p | ∃ y, (p.1, y) ∈ Dsq ∧ p.2 = J y}
  /-- Standard modular identity U_t (a xi) = sigma_t(a) xi, with
  sigma_t(a) = U_t a U_{-t}. -/
  modular : ∀ t : ℝ, ∀ a ∈ M,
    Ufun Fcal t (a ξ) = (Ufun Fcal t * a * Ufun Fcal (-t)) ξ

namespace StdForm

variable (S : StdForm H)

/-- U_t = e^{itD}. -/
def U (t : ℝ) : H →L[ℂ] H := Ufun S.Fcal t

/-- sigma_t(a) = U_t a U_{-t}. -/
def sigma (t : ℝ) (a : H →L[ℂ] H) : H →L[ℂ] H := S.U t * a * S.U (-t)

/-- The faithful normal state phi(a) = inner xi (a xi); this is the excerpt's
<a xi, xi> written in Mathlib's convention (Mathlib's inner is linear in the
second argument). -/
def phi (a : H →L[ℂ] H) : ℂ := inner ℂ S.ξ (a S.ξ)

/-- Fixed points of sigma in M, i.e. the centralizer M_phi. -/
def centralizer : Set (H →L[ℂ] H) :=
  {a | a ∈ S.M ∧ ∀ t : ℝ, S.sigma t a = a}

/-- The hypothesis M_phi = C1. -/
def ergodic : Prop :=
  S.centralizer = {a | ∃ c : ℂ, a = c • (1 : H →L[ℂ] H)}

/-- Predual norm of a functional psi on M: sup of |psi a| over the unit ball of M.
Junk-free here because the functionals used are bounded on the unit ball. -/
def predNorm (psi : (H →L[ℂ] H) → ℂ) : ℝ :=
  sSup ((fun a => ‖psi a‖) '' {a | a ∈ S.M ∧ ‖a‖ ≤ 1})

/-- D-spectral support of h in the set I: f(D) h = 0 for every bounded
continuous f vanishing on I. -/
def SpecSuppIn (h : H) (I : Set ℝ) : Prop :=
  ∀ f : ℝ → ℂ, IsBddCont f → (∀ x ∈ I, f x = 0) → S.Fcal f h = 0

end StdForm

/-- Free ultrafilter on ℕ. -/
def IsFreeUltra (ω : Ultrafilter ℕ) : Prop :=
  ∀ n : ℕ, ({n} : Set ℕ)ᶜ ∈ (ω : Filter ℕ)

/-- Uniform probability measure on [-k, k]; for k = 0 the Dirac mass at 0. -/
def unifMeas (k : ℕ) : Measure ℝ :=
  if k = 0 then Measure.dirac 0
  else ENNReal.ofReal (1 / (2 * (k : ℝ))) • volume.restrict (Icc (-(k : ℝ)) (k : ℝ))

/-- The mean m_t f = v: f is bounded continuous and the ultrafilter limit of
the integrals against unifMeas k is v. Relation form: no junk value for a
non-convergent limit, and no junk integral for a non-integrable f. -/
def HasMean (ω : Ultrafilter ℕ) (f : ℝ → ℝ) (v : ℝ) : Prop :=
  (Continuous f ∧ ∃ C : ℝ, ∀ t, |f t| ≤ C) ∧
    Tendsto (fun k : ℕ => ∫ t, f t ∂(unifMeas k)) (ω : Filter ℕ) (𝓝 v)

/-- Bounded recovery (rec:bounded), every quantifier as printed. The mean is
the relation HasMean; limsup_n m_t ||T U_t h_n||^2 > 0 is written as: some
c > 0 exceeds the limit-values frequently. -/
theorem reader_bounded_recovery (S : StdForm H) (hM : S.ergodic)
    (ω : Ultrafilter ℕ) (hω : IsFreeUltra ω)
    (T : H →L[ℂ] H) (s : ℝ) (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n)
    (hδlim : Tendsto δ atTop (𝓝 0))
    (h : ℕ → H) (hunit : ∀ n, ‖h n‖ = 1)
    (hsupp : ∀ n, S.SpecSuppIn (h n) (Icc (s - δ n) (s + δ n)))
    (hlim : ∃ c : ℝ, 0 < c ∧
      ∃ᶠ n in atTop, ∃ v : ℝ, HasMean ω (fun t => ‖T (S.U t (h n))‖ ^ 2) v ∧ c < v) :
    ∃ nj : ℕ → ℕ, StrictMono nj ∧
      ∃ (v : ℕ → H →L[ℂ] H) (Cs η : ℝ), 0 < η ∧ ∀ j,
        v j ∈ S.M ∧ ‖v j‖ ≤ Cs ∧ η ≤ ‖T (v j S.ξ)‖ ∧
        S.SpecSuppIn (v j S.ξ) (Icc (s - 4 * δ (nj j)) (s + 4 * δ (nj j))) := sorry

/-- A continuous phi-preserving action b : R acting on M by *-automorphisms. -/
structure PhiPresAction (S : StdForm H) where
  act : ℝ → (H →L[ℂ] H) → (H →L[ℂ] H)
  maps : ∀ s a, a ∈ S.M → act s a ∈ S.M
  surj : ∀ s, ∀ a ∈ S.M, ∃ x ∈ S.M, act s x = a
  zero : ∀ a, act 0 a = a
  add : ∀ s t a, act (s + t) a = act s (act t a)
  map_one : ∀ s, act s 1 = 1
  map_mul : ∀ s a b, a ∈ S.M → b ∈ S.M → act s (a * b) = act s a * act s b
  map_add : ∀ s a b, a ∈ S.M → b ∈ S.M → act s (a + b) = act s a + act s b
  map_smul : ∀ s (c : ℂ) a, a ∈ S.M → act s (c • a) = c • act s a
  map_star : ∀ s a, a ∈ S.M → act s (star a) = star (act s a)
  phi_pres : ∀ s a, a ∈ S.M → S.phi (act s a) = S.phi a
  /-- Stand-in for u-continuity: for each a in M and vectors x, y, the map
  s ↦ <y, b_s(a) x> is continuous (weak operator continuity, not the
  sigma-weak continuity that the excerpt asks for). -/
  cont : ∀ a ∈ S.M, ∀ x y : H, Continuous fun s => inner ℂ y (act s a x)

/-- Spectral intertwining rigidity (thm:rigidity): b_s = id_M for every s.
The premise (eq:flow-property) is written with the predual norm of
phi w_n - e^s w_n phi, where (phi w)(a) = phi(w a) and (w phi)(a) = phi(a w). -/
theorem reader_rigidity (S : StdForm H) (hM : S.ergodic) (A : PhiPresAction S)
    (hflow : ∀ s : ℝ, ∀ w : ℕ → H →L[ℂ] H, (∀ n, w n ∈ S.M) → (∃ C : ℝ, ∀ n, ‖w n‖ ≤ C) →
      ∀ a ∈ S.M,
        Tendsto (fun n => S.predNorm
          (fun b => S.phi (w n * b) - ((Real.exp s : ℝ) : ℂ) * S.phi (b * w n)))
          atTop (𝓝 0) →
        ∀ x : H, Tendsto (fun n => ‖(w n * a - A.act s a * w n) x‖) atTop (𝓝 0)) :
    ∀ s : ℝ, ∀ a ∈ S.M, A.act s a = a := sorry

end Setup

end

end ReaderC

/-
AMBIGUITIES AND CHOICES (reader C, O135)

1. Standard form. H is an abstract complex Hilbert space. M is a set of
   bounded operators with IsVonNeumann: unital, closed under +, *, complex
   scalars, adjoint, and equal to its bicommutant (von Neumann's theorem used
   as the definition; this is the usual definition). Cyclic: the set
   {a xi : a in M} is dense. Separating: a xi = 0 with a in M gives a = 0.
   Faithful normal state: phi(a) = inner xi (a xi) is a vector state, so it is
   normal; it is faithful because for a in M, phi(a* a) = 0 gives a xi = 0,
   then a = 0 by separation. Faithfulness is therefore not a separate field.

2. Convention. The excerpt's <a xi, xi> is linear in the first variable. Mathlib's
   inner is linear in the second variable, so the excerpt's <a xi, xi> is
   written as inner xi (a xi). The modular identities are recorded with the
   same meaning; phi is a state with phi(1) = 1 (not checked as a field).

3. Modular operator. Mathlib has no unbounded operators and no Tomita-Takesaki
   theory. The data are:
   - Fcal : (R -> C) -> B(H), a bounded functional calculus of D, required to
     be additive, multiplicative and *-preserving on bounded continuous
     functions with Fcal 1 = 1. The norm bound ||f(D)|| <= sup |f| and the
     spectral measure of D are NOT encoded; only these algebraic axioms.
   - U_t = Fcal(x ↦ e^{itx}) (function Ufun), so U_t = e^{itD}.
   - Dsq : Set (H x H) stands for the graph of Delta^{1/2}. Its positivity and
     self-adjointness are NOT encoded.
   - J : H -> H is an antiunitary involution given as additive, conjugate
     homogeneous, inner-product-reversing, and involutive. Surjectivity
     follows from involutivity.
   - tomita: the graph of the closed operator S = J Delta^{1/2} equals the
     closure in H x H of {(a xi, a* xi) : a in M}, and it equals
     {(x, J y) : (x, y) in Dsq}. This is the excerpt's S(a xi) = a* xi with
     S = J Delta^{1/2}.
   - modular: U_t (a xi) = sigma_t(a) xi for a in M, as in
     (eq:modular-identities). The excerpt's other identity, e^{D/2} a xi = xi a,
     is not written (Delta^{1/2} is only a graph).
   Consequence: the characterization of D and J is weaker than in the paper.
   Anything that depends on D beyond these axioms is not captured.

4. sigma_t(a) = U_t a U_{-t}, as printed. M_phi is {a in M : sigma_t a = a for all t}.
   "M_phi = C1" is written as this set equal to {c • 1 : c in C}.

5. D-spectral support of h in I: f(D) h = 0 for each bounded continuous f
   with f = 0 on I. This is the usual definition, written with IsBddCont.

6. Mean. unifMeas k is the uniform probability on [-k, k] (Lebesgue on the
   interval scaled by 1/(2k)). For k = 0 the excerpt's interval is a point,
   so I use the Dirac mass at 0; the choice does not affect the ultrafilter
   limit. The limit is a relation (HasMean): HasMean omega f v says the
   integrals against unifMeas k tend to v along omega. This avoids limUnder
   junk. Integrability: f must be bounded and continuous, so the integral is
   not a junk integral. The mean of a bounded continuous f exists for a free
   ultrafilter, but the code does not prove it; it asserts a value v only
   through HasMean.
   Free ultrafilter: every singleton's complement lies in omega (IsFreeUltra).
   The excerpt says only "a free ultrafilter omega on N". The mean
   m_t f is the value v with HasMean omega f v.

7. limsup. limsup_n m_t ||T U_t h_n||^2 > 0 is written as: there is c > 0
   with, for infinitely many n (frequently), some mean value v with c < v. For a
   sequence of values in [0, infinity) this is equivalent to limsup > 0. The
   means exist for each n (bounded continuous integrand), so no information is
   lost. Frequently is the ∃ᶠ filter, not a subsequence existential.

8. Bounded recovery. The subsequence is nj : N -> N strictly monotone. The
   bound C_* is the real Cs (finite by construction). The constant eta > 0 is
   chosen before the quantifier over j, as printed. Each v j is in M.
   Band: [s - 4 delta_{n_j}, s + 4 delta_{n_j}] as printed.
   Unit vectors: ||h n|| = 1. delta_n > 0 and delta -> 0 are included.
   The excerpt's hypothesis "M_phi = C1" is the hypothesis hM (ergodic).

9. Rigidity. The continuous phi-preserving action b : R -> Aut(M) is encoded
   as PhiPresAction: b_s is a unital *-homomorphism of M, a group action
   (b_0 = id, b_{s+t} = b_s b_t), surjective on M, phi-preserving, and
   WOT-continuous in s for each a in M. The excerpt asks for u-continuity
   (continuity of Aut(M) in the u-topology). WOT-continuity is a stand-in,
   flagged here. The surjectivity field is a consequence of the group
   action structure and is included for clarity.
   The predual norm ||phi w - e^s w phi||_{M_*} is the sup over the unit ball
   of M of |(phi w - e^s w phi)(a)|, with (phi w)(a) = phi(w a) and
   (w phi)(a) = phi(a w). The sup is junk-free only because the functional is
   bounded on the unit ball (it is, since phi is a bounded functional).
   Each premise of (eq:flow-property) is included: uniform bound, a in M,
   predual norm -> 0 implies strong convergence of w_n a - b_s(a) w_n.
   The conclusion b_s = id_M is for every s, as printed.

10. Theorem 1.1 (type III_1 factor with separable predual, BC(M, phi) = C1)
    is NOT written. Reason: the excerpt uses the symbol BC and the phrase
    "type III_1 factor" but does not define the bicentralizer BC(M, phi) or
    the type III_1 condition (Connes' invariant S(M) = [0, infinity) or the
    lack of a Connes-type definition). Mathlib has no type III classification
    either. I cannot write it from the excerpt alone.

11. Not written: the abstract sentence (it describes the theorems above), the
    remark about the conditional expectation (HI2017), and the sentence about
    the announced absolute theorem. These are not claims in the excerpt's
    numbered statements.
-/

end WrapC
