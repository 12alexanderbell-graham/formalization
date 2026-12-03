import Mathlib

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
