import Mathlib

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
