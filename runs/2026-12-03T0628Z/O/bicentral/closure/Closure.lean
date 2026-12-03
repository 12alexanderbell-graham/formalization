import Readings.bicentral
import ComparatorChallenges.BoundedRecovery

/-!
# Closure of family `bicentral` (O135) against `ComparatorChallenges/BoundedRecovery.lean`

The frozen challenge has one theorem, `OAI.BoundedRecovery.bounded_recovery` (Theorem
`rec:bounded`, bounded recovery). Scope document 290 lists only this result and says "The absolute
bicentralizer conjecture is not included".

## Links (reader theorem → status)

* `ReaderA.reading_bounded_recovery` → **closed** (`closure_A_reading_bounded_recovery`) from
  `bounded_recovery`, via `frozenOfA`: reader A's `ModularData` (star algebra map `Φ`, sequential
  normality `Φ_seq`, involutive `J`, `tomita` + `core` with the truncations `exp (min s N / 2)`)
  builds a frozen `StandardModularData` with the same `M`, `ξ`, `J` and calculus. Bridges:
  `nondegenerate_of_seq` (nondegeneracy from `Φ_seq`, bump functions), `A_trunc_eq` (A's
  truncation is the frozen `halfExponentialCutoff`), `tomita_graph_of` (the frozen closed-graph
  identity from "`Mξ ⊆ dom`, `Δ^{1/2} aξ = J a*ξ`" + "core", using `halfGraph_isClosed`),
  `A_expIt_eq` (same unitary group), spectral support and centralizer by definition,
  `le_atTop_of_le_cofinite` (free ultrafilter), `hpositive_of` (A's genuine `ω`-limits `a n`,
  frequently `≥ ε`, give the frozen `0 < limsup fixedMean`: `limUnder` is the limit, and the
  sequence is bounded by `‖T‖²` since the frozen `U_t` is unitary, `norm_unitary_apply`).
* `ReaderB.readingRecBounded` → **closed** (`closure_B_readingRecBounded`), via `frozenOfB`:
  `calcB` (B's `fcal` on bounded continuous functions is a star algebra map), `seqB`, `JB`
  (B's `J` is a semilinear isometry, an equivalence by involutivity), and `B_conv_iff`: B's
  truncations `e^{x/2}/(1 + e^x/(n+1))` and the frozen `exp (min n x / 2)` define the same graph
  (`calc_eq_of_tendsto`: both are `{(h, w) | ∀ N, g_N(D) h = ρ_N(D) w}` for bounded ratios
  `ρ_N`); `B_unitary` (`exp (I t x)` vs `exp ((t x) I)`), `B_support_iff` (B's supports quantify
  over functions with `IsBC`, the frozen over `ℝ →ᵇ ℂ`), the mean with `1/(2k)` = `(2k)⁻¹`.
  B's extra hypotheses (faithful, normal) are unused.
* `ReaderC.reader_bounded_recovery` → **open, (c)**, with the gap in the model proved and the
  reading proved modulo the named bridge `BridgeC` (`closure_C_reader_bounded_recovery_of_bridge`:
  everything else, free ultrafilter `IsFreeUltra` = `le_atTop_iff_free`, the mean `unifMeas` =
  `unifMeas_integral`, "frequently some mean value `> c`" = `hpositive_of_freq`, centralizer,
  supports, is bridged). `BridgeC` (from C's `StdForm`, frozen data with the same `M`, `ξ`, `U_t`
  and spectral supports) is not available, and is false in general as a model statement:
  - `readerC_tomita_vacuous` (proved): C's `tomita` field holds for EVERY `M`, `ξ`, involutive `J`
    with a suitable `Dsq`, and `Dsq` is linked to `Fcal` by no field; C's only link between `Fcal`
    and `(M, ξ)` is `modular` (`U_t aξ = σ_t(a) ξ`, i.e. `U_t ξ = ξ`). So C's `U_t` need not be the
    modular group, C's `ergodic` need not be the frozen `ScalarCentralizer`. By contrast the
    frozen Tomita graph pins `D` (`frozen_tomita_pins_D`, proved: a frozen calculus `f ↦ f(c)`
    forces `c = 0`).
  - C's `Fcal` has no normality (no continuity under bounded pointwise limits) and no
    `ℂ`-linearity, so it need not come from a spectral measure (e.g. `f ↦ conj (f 0)` satisfies
    every `Fcal` axiom); a frozen `RealSpectralCalculus` must be a `ℂ`-linear star map with a
    nondegenerate compactly supported part.
  Informal witness that `BridgeC` fails: `M` = diagonal `2×2` matrices on `ℂ²`, `ξ = (1,1)/√2`,
  `D = [[1,-1],[-1,1]]` (`Dξ = 0`): C's axioms and `ergodic` hold (the centralizer is `ℂ1`), but
  the true modular group of `(M, ξ)` is trivial (`φ` is a trace on an abelian algebra), so no
  frozen data on `(M, ξ)` is scalar-centralizing. (Not formalized: needs uniqueness of the polar
  decomposition of the Tomita operator.) Whether C's reading itself is true is open: in finite
  dimension it holds trivially, a counterexample would need an infinite-dimensional model.
* `ReaderA.reading_rigidity`, `ReaderB.readingRigidity`, `ReaderC.reader_rigidity`
  (thm:rigidity, spectral intertwining rigidity) → **no frozen statement**, (c). Scope document
  290 lists only bounded recovery and does not mention rigidity: **undisclosed** omission.
* `ReaderA.reading_thm_main` (Theorem 1.1, `BC(M, φ) = ℂ1` for type `III₁` factors with
  separable predual, all faithful normal states) → **no frozen statement**, (c). This is the
  absolute bicentralizer conjecture, which scope document 290 explicitly excludes ("The absolute
  bicentralizer conjecture is not included"): **disclosed**. (Readers B and C did not state it.)

## Auditing the frozen statement

* Not vacuous: `exampleData` (`H = ℂ`, `M = B(ℂ)` (`topVN`), `ξ = 1`, `D` = evaluation at `0`,
  `J` = conjugation) is a `StandardModularData` with `ScalarCentralizer` (`exampleData_scalar`),
  and `frozen_hypotheses_satisfiable` proves ALL hypotheses of `bounded_recovery` at once on it
  (`T = 1`, `s = 0`, `δ_n = 1/(n+1)`, `h_n = 1`, `ω` = hyperfilter, positive `limsup` = 1).
* `hfree` is exactly "`ω` free": `le_atTop_iff_free` (`ω ≤ atTop ↔ ∀ n, {n}ᶜ ∈ ω`).
* `fixedMean` is the genuine `ω`-limit for the frozen integrand: `frozen_fixedMean_tendsto`
  (the averages are bounded by `‖T‖²`, `abs_symmetricAverage_le`, `norm_unitary_apply`, and a
  bounded sequence converges along an ultrafilter, so `limUnder` is the limit). The interval
  integral itself is genuine only if `t ↦ ‖T U_t h‖²` is integrable; strong continuity of the
  frozen `unitary` (from `nondegenerate`, `‖U_t‖ = 1` and `NonUnitalStarAlgHom.norm_apply_le`,
  with `t ↦ e^{itu} f` norm-continuous for compactly supported `f`) is true but NOT formalized
  here (time box). It does not affect the closures: readers A, B, C average the same Bochner
  interval integral.
* `halfGraph` is the graph of `Δ^{1/2} = e^{D/2}` for a sequentially normal calculus: it equals
  `{(h, w) | ∀ N, cutoff_N(D) h = ρ_N(D) w}` (`halfGraph_eq`), is closed (`halfGraph_isClosed`),
  and does not depend on the monotone truncation family (`B_conv_iff`). With `J` involutive the
  frozen `tomita_graph` says that the closure of `aξ ↦ a*ξ` is `J Δ^{1/2}` (S = JΔ^{1/2}), as in
  the paper (`tomita_graph_of` derives it from the paper's two statements). Caveat: the frozen
  `RealSpectralCalculus` has no sequential normality field; `halfGraph` is "the graph" only
  through the (true) fact that a nondegenerate star map `C_b(ℝ) → B(H)` comes from a spectral
  measure, which is not formalized here.

No finding against the frozen statement: it matches the paper's `rec:bounded` (quantifiers,
`4δ_{n_j}` bands, `C_* < ∞`, `η > 0` before `∀ j`).
-/

namespace BicentralClosure

open Filter Topology Set
open OAI.BoundedRecovery
open scoped BoundedContinuousFunction

section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Sequential normality of a bounded continuous calculus (reader A's `Φ_seq`). -/
def SeqNormal (Φ : (ℝ →ᵇ ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) : Prop :=
  ∀ (f : ℕ → ℝ →ᵇ ℂ) (f₀ : ℝ →ᵇ ℂ), (∃ C : ℝ, ∀ n, ‖f n‖ ≤ C) →
    (∀ s, Tendsto (fun n => f n s) atTop (𝓝 (f₀ s))) →
    ∀ h : H, Tendsto (fun n => Φ (f n) h) atTop (𝓝 (Φ f₀ h))

/-! ### Some bounded continuous functions -/

/-- Real-valued helper: a bounded continuous function from a continuous real function with a
bound on its absolute value. -/
noncomputable def ofReal' (f : ℝ → ℝ) (hf : Continuous f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => ((f x : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp hf) C (fun x => by simpa [Complex.norm_real] using hC x)

@[simp] lemma ofReal'_apply (f : ℝ → ℝ) (hf : Continuous f) (C : ℝ) (hC : ∀ x, |f x| ≤ C)
    (x : ℝ) : ofReal' f hf C hC x = ((f x : ℝ) : ℂ) := rfl

/-- `u ↦ max 0 (min 1 (n + 1 - |u|))`: compactly supported, equal to `1` on `[-n, n]`. -/
noncomputable def bump (n : ℕ) : ℝ →ᵇ ℂ :=
  ofReal' (fun u => max 0 (min 1 ((n : ℝ) + 1 - |u|))) (by fun_prop) 1 (fun x => by
    rw [abs_le]; constructor
    · linarith [le_max_left (0 : ℝ) (min 1 ((n : ℝ) + 1 - |x|))]
    · exact max_le (by norm_num) (min_le_left _ _))

lemma bump_hasCompactSupport (n : ℕ) : HasCompactSupport (bump n : ℝ → ℂ) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -((n : ℝ) + 1)) (b := (n : ℝ) + 1))
    (fun x hx => ?_)
  have hx' : (n : ℝ) + 1 < |x| := by
    by_contra hc
    exact hx (abs_le.mp (not_lt.mp hc))
  simp only [bump, ofReal'_apply, Complex.ofReal_eq_zero]
  exact max_eq_left (le_trans (min_le_right _ _) (by linarith))

lemma bump_tendsto (x : ℝ) : Tendsto (fun n => bump n x) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_ge |x|
  filter_upwards [eventually_ge_atTop N] with n hn
  have : (1 : ℝ) ≤ (n : ℝ) + 1 - |x| := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simp [bump, min_eq_left this]

lemma bump_norm (n : ℕ) : ‖bump n‖ ≤ 1 := by
  refine (BoundedContinuousFunction.norm_le zero_le_one).2 (fun x => ?_)
  simp only [bump, ofReal'_apply, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_le]; constructor
  · linarith [le_max_left (0 : ℝ) (min 1 ((n : ℝ) + 1 - |x|))]
  · exact max_le (by norm_num) (min_le_left _ _)

/-- `ρ_N(u) = exp((min N u - u)/2) ∈ (0, 1]`, so that `cutoff_N = ρ_N · e^{u/2}`. -/
noncomputable def rho (N : ℕ) : ℝ →ᵇ ℂ :=
  ofReal' (fun u => Real.exp ((min (N : ℝ) u - u) / 2)) (by fun_prop) 1 (fun x => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith [min_le_right (N : ℝ) x]))

lemma rho_norm (N : ℕ) : ‖rho N‖ ≤ 1 := by
  refine (BoundedContinuousFunction.norm_le zero_le_one).2 (fun x => ?_)
  simp only [rho, ofReal'_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by linarith [min_le_right (N : ℝ) x])

lemma rho_tendsto (x : ℝ) : Tendsto (fun N => rho N x) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_ge x
  filter_upwards [eventually_ge_atTop N] with n hn
  have : x ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
  simp [rho, min_eq_right this]

lemma cutoff_apply (N : ℕ) (x : ℝ) :
    halfExponentialCutoff N x = ((Real.exp (min (N : ℝ) x / 2) : ℝ) : ℂ) := rfl

lemma cutoff_eq_rho_mul (N : ℕ) (x : ℝ) :
    halfExponentialCutoff N x = rho N x * ((Real.exp (x / 2) : ℝ) : ℂ) := by
  rw [cutoff_apply]
  simp only [rho, ofReal'_apply, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2; ring

lemma cutoff_tendsto (x : ℝ) :
    Tendsto (fun m => halfExponentialCutoff m x) atTop (𝓝 ((Real.exp (x / 2) : ℝ) : ℂ)) := by
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_ge x
  filter_upwards [eventually_ge_atTop N] with n hn
  have : x ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
  rw [cutoff_apply, min_eq_right this]

lemma rho_mul_cutoff_norm (N m : ℕ) : ‖rho N * halfExponentialCutoff m‖ ≤ Real.exp (N / 2) := by
  refine (BoundedContinuousFunction.norm_le (Real.exp_pos _).le).2 (fun x => ?_)
  rw [BoundedContinuousFunction.mul_apply, cutoff_apply]
  simp only [rho, ofReal'_apply, ← Complex.ofReal_mul, ← Real.exp_add, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (by
    linarith [min_le_right (m : ℝ) x, min_le_left (N : ℝ) x])

/-! ### The key identity: a graph point of `e^{D/2}` along one truncation family -/

variable (Φ : (ℝ →ᵇ ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))

/-- If `Φ (k m) h → w`, `k m → e` pointwise, `g = ρ · e` and `ρ · k m` is uniformly bounded, then
`Φ g h = Φ ρ w`. -/
lemma calc_eq_of_tendsto (hΦ : SeqNormal Φ) (k : ℕ → ℝ →ᵇ ℂ) (ρ g : ℝ →ᵇ ℂ) (e : ℝ → ℂ)
    (hk : ∀ x, Tendsto (fun m => k m x) atTop (𝓝 (e x))) (hg : ∀ x, g x = ρ x * e x) (C : ℝ)
    (hC : ∀ m, ‖ρ * k m‖ ≤ C) {h w : H} (hw : Tendsto (fun m => Φ (k m) h) atTop (𝓝 w)) :
    Φ g h = Φ ρ w := by
  have h1 : Tendsto (fun m => Φ (ρ * k m) h) atTop (𝓝 (Φ g h)) :=
    hΦ _ _ ⟨C, hC⟩ (fun x => by
      simp only [BoundedContinuousFunction.mul_apply, hg]
      exact (hk x).const_mul _) h
  have h2 : Tendsto (fun m => Φ (ρ * k m) h) atTop (𝓝 (Φ ρ w)) := by
    simp only [map_mul, ContinuousLinearMap.mul_apply]
    exact ((Φ ρ).continuous.tendsto w).comp hw
  exact tendsto_nhds_unique h1 h2

lemma tendsto_of_calc_eq (hΦ : SeqNormal Φ) (ρ g : ℕ → ℝ →ᵇ ℂ)
    (hρ1 : ∀ x, Tendsto (fun N => ρ N x) atTop (𝓝 1)) (hρb : ∀ N, ‖ρ N‖ ≤ 1) {h w : H}
    (heq : ∀ N, Φ (g N) h = Φ (ρ N) w) : Tendsto (fun N => Φ (g N) h) atTop (𝓝 w) := by
  have := hΦ ρ 1 ⟨1, hρb⟩ (fun x => by simpa using hρ1 x) w
  simp only [map_one, ContinuousLinearMap.one_apply] at this
  simpa only [heq] using this

/-- The frozen `halfGraph` is `{(h, w) | ∀ N, cutoff_N(D) h = ρ_N(D) w}` for a sequentially
normal calculus. -/
lemma halfGraph_eq (D : RealSpectralCalculus H) (hΦ : SeqNormal D.calculus) :
    D.halfGraph = {p | ∀ N, D.calculus (halfExponentialCutoff N) p.1 = D.calculus (rho N) p.2} := by
  ext p
  constructor
  · intro hp N
    exact calc_eq_of_tendsto D.calculus hΦ (fun m => halfExponentialCutoff m) (rho N)
      (halfExponentialCutoff N) _ cutoff_tendsto (cutoff_eq_rho_mul N) _
      (rho_mul_cutoff_norm N) hp
  · intro hp
    exact tendsto_of_calc_eq D.calculus hΦ rho _ rho_tendsto rho_norm hp

/-- The frozen `halfGraph` is closed (the graph of `Δ^{1/2}` is closed) for a sequentially
normal calculus. -/
lemma halfGraph_isClosed (D : RealSpectralCalculus H) (hΦ : SeqNormal D.calculus) :
    IsClosed D.halfGraph := by
  rw [halfGraph_eq D hΦ, Set.setOf_forall]
  exact isClosed_iInter fun N => isClosed_eq
    ((D.calculus (halfExponentialCutoff N)).continuous.comp continuous_fst)
    ((D.calculus (rho N)).continuous.comp continuous_snd)

/-- Nondegeneracy from sequential normality (bump functions increasing to `1`). -/
lemma nondegenerate_of_seq (hΦ : SeqNormal Φ) :
    Dense {h : H | ∃ f : ℝ →ᵇ ℂ, HasCompactSupport (f : ℝ → ℂ) ∧ ∃ k : H, Φ f k = h} := by
  refine dense_iff_closure_eq.2 (Set.eq_univ_of_forall fun h => ?_)
  have := hΦ bump 1 ⟨1, bump_norm⟩ (fun x => by simpa using bump_tendsto x) h
  simp only [map_one, ContinuousLinearMap.one_apply] at this
  exact mem_closure_of_tendsto this
    (Eventually.of_forall fun n => ⟨bump n, bump_hasCompactSupport n, h, rfl⟩)

/-- The Tomita graph identity from "`Mξ ⊆ dom Δ^{1/2}` with `Δ^{1/2} aξ = J a*ξ`" and "`Mξ` is a
core", for a sequentially normal calculus and an involutive `J`. -/
lemma tomita_graph_of (D : RealSpectralCalculus H) (hΦ : SeqNormal D.calculus)
    (M : VonNeumannAlgebra H) (ξ : H) (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : ∀ x, J (J x) = x)
    (hsub : ∀ a ∈ M, (a ξ, J (star a ξ)) ∈ D.halfGraph)
    (hcore : ∀ x q : H, (x, q) ∈ D.halfGraph → ∃ a : ℕ → H →L[ℂ] H, (∀ n, a n ∈ M) ∧
      Tendsto (fun n => a n ξ) atTop (𝓝 x) ∧ Tendsto (fun n => J (star (a n) ξ)) atTop (𝓝 q)) :
    closure {p : H × H | ∃ a : H →L[ℂ] H, a ∈ M ∧ p = (a ξ, (star a) ξ)} =
      {p | ∃ q : H, (p.1, q) ∈ D.halfGraph ∧ p.2 = J q} := by
  have hR : {p : H × H | ∃ q : H, (p.1, q) ∈ D.halfGraph ∧ p.2 = J q} =
      (fun p : H × H => (p.1, J p.2)) ⁻¹' D.halfGraph := by
    ext p
    constructor
    · rintro ⟨q, hq, h2⟩
      show (p.1, J p.2) ∈ D.halfGraph
      rw [h2, hJ]
      exact hq
    · intro hp
      exact ⟨J p.2, hp, (hJ _).symm⟩
  apply Set.Subset.antisymm
  · rw [hR]
    refine closure_minimal ?_ ((halfGraph_isClosed D hΦ).preimage
      (continuous_fst.prodMk (J.continuous.comp continuous_snd)))
    rintro p ⟨a, ha, rfl⟩
    exact hsub a ha
  · rintro p ⟨q, hq, hp2⟩
    obtain ⟨a, haM, ha1, ha2⟩ := hcore p.1 q hq
    have h2 : Tendsto (fun n => star (a n) ξ) atTop (𝓝 p.2) := by
      rw [hp2]
      have := (J.continuous.tendsto q).comp ha2
      simpa [Function.comp_def, hJ] using this
    have : Tendsto (fun n => (a n ξ, star (a n) ξ)) atTop (𝓝 (p.1, p.2)) := ha1.prodMk_nhds h2
    exact mem_closure_of_tendsto this (Eventually.of_forall fun n => ⟨a n, haM n, rfl⟩)

/-! ### The frozen unitary group is isometric; the frozen averages are bounded -/

lemma spectralCharacter_unitary (t : ℝ) : spectralCharacter t ∈ unitary (ℝ →ᵇ ℂ) := by
  rw [Unitary.mem_iff]
  constructor <;> ext u <;>
    simp [spectralCharacter, BoundedContinuousFunction.mul_apply, ← Complex.exp_conj,
      ← Complex.exp_add, Complex.conj_ofReal]

lemma unitary_mem (D : RealSpectralCalculus H) (t : ℝ) :
    D.unitary t ∈ unitary (H →L[ℂ] H) := by
  have hu := spectralCharacter_unitary t
  rw [Unitary.mem_iff] at hu ⊢
  simp only [RealSpectralCalculus.unitary, ← map_star, ← map_mul, hu.1, hu.2, map_one, and_self]

lemma norm_unitary_apply (D : RealSpectralCalculus H) (t : ℝ) (x : H) :
    ‖D.unitary t x‖ = ‖x‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (unitary_mem D t) x

lemma abs_symmetricAverage_le {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ t, |f t| ≤ C) (k : ℕ) :
    |symmetricAverage f k| ≤ C := by
  unfold symmetricAverage
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hC
  · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(k : ℝ)) (b := k)
      (f := f) (C := C) (fun t _ => by simpa [Real.norm_eq_abs] using hf t)
    rw [Real.norm_eq_abs] at hI
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * (k : ℝ))⁻¹)]
    calc (2 * (k : ℝ))⁻¹ * |∫ t in -(k : ℝ)..(k : ℝ), f t|
        ≤ (2 * (k : ℝ))⁻¹ * (C * |(k : ℝ) - -(k : ℝ)|) :=
          mul_le_mul_of_nonneg_left hI (by positivity)
      _ = C := by
          rw [abs_of_pos (by linarith)]
          field_simp
          ring

lemma integrand_bound (D : RealSpectralCalculus H) (T : H →L[ℂ] H) {x : H} (hx : ‖x‖ = 1)
    (t : ℝ) : |‖T (D.unitary t x)‖ ^ 2| ≤ ‖T‖ ^ 2 := by
  rw [abs_of_nonneg (by positivity)]
  have := T.le_opNorm (D.unitary t x)
  rw [norm_unitary_apply, hx, mul_one] at this
  exact pow_le_pow_left₀ (norm_nonneg _) this 2

/-- From genuine `ω`-limits `a n` of the averages, frequently `≥ ε > 0`, the frozen
`limsup`-hypothesis follows (no junk: the `limUnder` is the limit and the sequence is bounded). -/
lemma hpositive_of (S : StandardModularData H) (omega : Ultrafilter ℕ) (T : H →L[ℂ] H)
    (h : ℕ → H) (hunit : ∀ n, ‖h n‖ = 1) (a : ℕ → ℝ)
    (ha : ∀ n, Tendsto (symmetricAverage (fun t => ‖T (S.D.unitary t (h n))‖ ^ 2))
      (omega : Filter ℕ) (𝓝 (a n)))
    (hfr : ∃ ε > 0, ∃ᶠ n in atTop, ε ≤ a n) :
    0 < Filter.limsup
      (fun n => fixedMean omega (fun t => ‖T (S.D.unitary t (h n))‖ ^ 2)) atTop := by
  obtain ⟨ε, hε, hfr⟩ := hfr
  have hfm : (fun n => fixedMean omega (fun t => ‖T (S.D.unitary t (h n))‖ ^ 2)) = a := by
    funext n
    exact (ha n).limUnder_eq
  have hbd : ∀ n, a n ≤ ‖T‖ ^ 2 := fun n =>
    le_of_tendsto' (ha n) fun k =>
      (le_abs_self _).trans (abs_symmetricAverage_le (by positivity)
        (integrand_bound S.D T (hunit n)) k)
  rw [hfm]
  exact hε.trans_le (le_limsup_of_frequently_le hfr (isBoundedUnder_of ⟨_, hbd⟩))

/-- `hfree` is exactly "`ω` is free" (every cofinite set, equivalently every co-singleton, is in
`ω`). -/
lemma le_atTop_iff_free (omega : Ultrafilter ℕ) :
    (omega : Filter ℕ) ≤ atTop ↔ ∀ n : ℕ, ({n}ᶜ : Set ℕ) ∈ (omega : Filter ℕ) := by
  constructor
  · intro h n
    exact mem_of_superset (h (Ioi_mem_atTop n)) (fun m hm => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact (ne_of_gt hm))
  · intro h
    refine (atTop_basis.ge_iff).2 (fun N _ => ?_)
    have : (⋂ n ∈ Finset.range N, ({n}ᶜ : Set ℕ)) ∈ (omega : Filter ℕ) :=
      (Filter.biInter_finset_mem _).2 (fun n _ => h n)
    refine mem_of_superset this (fun m hm => ?_)
    simp only [Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff,
      Set.mem_singleton_iff] at hm
    by_contra hc
    exact hm m (not_le.mp hc) rfl

lemma le_atTop_of_le_cofinite (omega : Ultrafilter ℕ) (h : (omega : Filter ℕ) ≤ cofinite) :
    (omega : Filter ℕ) ≤ atTop := by
  rwa [← Nat.cofinite_eq_atTop]

end Generic

/-! ## Reader A -/

section ReaderABridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma A_trunc_eq (N : ℕ) : ReaderA.halfExpTrunc N = halfExponentialCutoff N := by
  ext u
  simp [ReaderA.halfExpTrunc, halfExponentialCutoff, min_comm]

lemma A_expIt_eq (t : ℝ) : ReaderA.expIt t = spectralCharacter t := by
  ext u
  simp [ReaderA.expIt, spectralCharacter]

/-- Reader A's calculus as a frozen `RealSpectralCalculus` (nondegeneracy from `Φ_seq`). -/
noncomputable def DA {M : VonNeumannAlgebra H} {ξ : H} (md : ReaderA.ModularData M ξ) :
    RealSpectralCalculus H :=
  ⟨md.Φ, nondegenerate_of_seq md.Φ md.Φ_seq⟩

/-- Reader A's modular data give frozen modular data with the same `M`, `ξ`, `J`, calculus. -/
noncomputable def frozenOfA (M : VonNeumannAlgebra H) (ξ : H)
    (hξ : ReaderA.IsStandardVector M ξ) (md : ReaderA.ModularData M ξ) :
    StandardModularData H where
  M := M
  xi := ξ
  norm_xi := hξ.1
  cyclic := hξ.2.1
  separating := hξ.2.2
  D := DA md
  J := md.J
  conjugation := md.J_invol
  tomita_graph := tomita_graph_of (DA md) md.Φ_seq M ξ md.J md.J_invol
    (fun a ha => by
      show Tendsto (fun n => md.Φ (halfExponentialCutoff n) (a ξ)) atTop _
      simpa only [A_trunc_eq] using md.tomita a ha)
    (fun x q hq => md.core x q (by
      have hq' : Tendsto (fun n => md.Φ (halfExponentialCutoff n) x) atTop (𝓝 q) := hq
      simpa only [A_trunc_eq] using hq'))

lemma A_unitary (M : VonNeumannAlgebra H) (ξ : H) (hξ : ReaderA.IsStandardVector M ξ)
    (md : ReaderA.ModularData M ξ) (t : ℝ) :
    (frozenOfA M ξ hξ md).D.unitary t = md.U t := by
  show md.Φ (spectralCharacter t) = md.Φ (ReaderA.expIt t)
  rw [A_expIt_eq]

/-- Reader A's `rec:bounded`: closed from `OAI.BoundedRecovery.bounded_recovery`. -/
theorem closure_A_reading_bounded_recovery : type_of% @ReaderA.reading_bounded_recovery := by
  intro H _ _ _ M ξ hξ md herg ω hω T s δ hδpos hδ h hunit hsupp hpos
  have hU : ∀ t, (frozenOfA M ξ hξ md).D.unitary t = md.U t := A_unitary M ξ hξ md
  have hscalar : (frozenOfA M ξ hξ md).ScalarCentralizer := by
    intro a ha hfix
    have hc : a ∈ md.centralizer := ⟨ha, fun t => by
      have := hfix t
      simpa only [StandardModularData.sigma, ReaderA.ModularData.σ, hU] using this⟩
    rw [herg] at hc
    obtain ⟨c, hc⟩ := hc
    exact ⟨c, hc.symm⟩
  obtain ⟨a, ha, hfr⟩ := hpos
  have hpositive := hpositive_of (frozenOfA M ξ hξ md) ω T h hunit a (fun n => by
    have := ha n
    simp only [hU]
    exact this) hfr
  obtain ⟨nj, hnj, v, C, η, hη, hv⟩ := bounded_recovery (frozenOfA M ξ hξ md) hscalar ω
    (le_atTop_of_le_cofinite ω hω) T s δ hδpos hδ h hunit hsupp hpositive
  exact ⟨nj, v, C, η, hnj, hη, hv⟩

end ReaderABridge

/-! ## Reader B -/

section ReaderBBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma isBC_coe (f : ℝ →ᵇ ℂ) : ReaderB.IsBC f := ⟨f.continuous, ‖f‖, f.norm_coe_le_norm⟩

/-- Reader B's `fcal`, restricted to bounded continuous functions, is a star algebra map. -/
noncomputable def calcB {M : VonNeumannAlgebra H} {ξ : H} {J : H →ₛₗᵢ[starRingEnd ℂ] H}
    (fcal : (ℝ → ℂ) → (H →L[ℂ] H)) (hmod : ReaderB.IsModular M ξ J fcal) :
    (ℝ →ᵇ ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun f := fcal f
  map_one' := by
    show fcal ((1 : ℝ →ᵇ ℂ) : ℝ → ℂ) = 1
    rw [BoundedContinuousFunction.coe_one]
    exact hmod.fcal_one
  map_mul' f g := by
    show fcal ((f * g : ℝ →ᵇ ℂ) : ℝ → ℂ) = fcal f * fcal g
    rw [BoundedContinuousFunction.coe_mul]
    exact hmod.fcal_mul _ _ (isBC_coe f) (isBC_coe g)
  map_zero' := by
    show fcal ((0 : ℝ →ᵇ ℂ) : ℝ → ℂ) = 0
    have hbc0 : ReaderB.IsBC (0 : ℝ → ℂ) := ⟨continuous_const, 0, fun _ => by simp⟩
    have := hmod.fcal_add 0 0 hbc0 hbc0
    rw [BoundedContinuousFunction.coe_zero]
    simpa using this
  map_add' f g := by
    show fcal ((f + g : ℝ →ᵇ ℂ) : ℝ → ℂ) = fcal f + fcal g
    rw [BoundedContinuousFunction.coe_add]
    exact hmod.fcal_add _ _ (isBC_coe f) (isBC_coe g)
  commutes' c := by
    show fcal ((algebraMap ℂ (ℝ →ᵇ ℂ) c : ℝ →ᵇ ℂ) : ℝ → ℂ) = algebraMap ℂ (H →L[ℂ] H) c
    have h1 : ((algebraMap ℂ (ℝ →ᵇ ℂ) c : ℝ →ᵇ ℂ) : ℝ → ℂ) = c • (fun _ : ℝ => (1 : ℂ)) := by
      ext x; simp [BoundedContinuousFunction.algebraMap_apply]
    rw [h1, hmod.fcal_smul c _ ⟨continuous_const, 1, fun _ => by simp⟩, hmod.fcal_one,
      Algebra.algebraMap_eq_smul_one]
  map_star' f := by
    show fcal ((star f : ℝ →ᵇ ℂ) : ℝ → ℂ) = star (fcal f)
    have : ((star f : ℝ →ᵇ ℂ) : ℝ → ℂ) = fun x => (starRingEnd ℂ) (f x) := by
      ext x; simp [BoundedContinuousFunction.star_apply]
    rw [this]
    exact hmod.fcal_star _ (isBC_coe f)

lemma calcB_apply {M : VonNeumannAlgebra H} {ξ : H} {J : H →ₛₗᵢ[starRingEnd ℂ] H}
    (fcal : (ℝ → ℂ) → (H →L[ℂ] H)) (hmod : ReaderB.IsModular M ξ J fcal) (f : ℝ →ᵇ ℂ) :
    calcB fcal hmod f = fcal f := rfl

lemma seqB {M : VonNeumannAlgebra H} {ξ : H} {J : H →ₛₗᵢ[starRingEnd ℂ] H}
    (fcal : (ℝ → ℂ) → (H →L[ℂ] H)) (hmod : ReaderB.IsModular M ξ J fcal) :
    SeqNormal (calcB fcal hmod) := by
  intro f f₀ hC hpt h
  obtain ⟨C, hC⟩ := hC
  exact hmod.fcal_normal (fun n => (f n : ℝ → ℂ)) f₀ C (fun n => isBC_coe _) (isBC_coe _)
    (fun n x => ((f n).norm_coe_le_norm x).trans (hC n)) hpt h

noncomputable def DB {M : VonNeumannAlgebra H} {ξ : H} {J : H →ₛₗᵢ[starRingEnd ℂ] H}
    (fcal : (ℝ → ℂ) → (H →L[ℂ] H)) (hmod : ReaderB.IsModular M ξ J fcal) :
    RealSpectralCalculus H :=
  ⟨calcB fcal hmod, nondegenerate_of_seq _ (seqB fcal hmod)⟩

/-- Reader B's truncation `e^{x/2}/(1 + e^x/(m+1))` as a bounded continuous function. -/
lemma bht_bound (m : ℕ) (x : ℝ) :
    |Real.exp (x / 2) / (1 + Real.exp x / ((m : ℝ) + 1))| ≤ (m : ℝ) + 1 := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hx : Real.exp x = Real.exp (x / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hd : 0 < 1 + Real.exp x / ((m : ℝ) + 1) := by positivity
  rw [abs_of_pos (div_pos (Real.exp_pos _) hd), div_le_iff₀ hd, hx]
  have hy0 : 0 < Real.exp (x / 2) := Real.exp_pos _
  have : ((m : ℝ) + 1) * (1 + Real.exp (x / 2) ^ 2 / ((m : ℝ) + 1)) =
      (m : ℝ) + 1 + Real.exp (x / 2) ^ 2 := by
    field_simp
  rw [this]
  nlinarith [sq_nonneg (Real.exp (x / 2) - 1), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

noncomputable def bht (m : ℕ) : ℝ →ᵇ ℂ :=
  ofReal' (fun x => Real.exp (x / 2) / (1 + Real.exp x / ((m : ℝ) + 1)))
    (by
      refine Continuous.div (by fun_prop) (by fun_prop) (fun x => ?_)
      have : 0 < 1 + Real.exp x / ((m : ℝ) + 1) := by positivity
      exact this.ne')
    ((m : ℝ) + 1) (bht_bound m)

lemma bht_coe (m : ℕ) : (bht m : ℝ → ℂ) = ReaderB.expHalfTrunc m := rfl

/-- `σ_m(x) = 1/(1 + e^x/(m+1)) ∈ (0, 1]`, so that `bht m = σ_m · e^{x/2}`. -/
noncomputable def sig (m : ℕ) : ℝ →ᵇ ℂ :=
  ofReal' (fun x => 1 / (1 + Real.exp x / ((m : ℝ) + 1)))
    (by
      refine Continuous.div (by fun_prop) (by fun_prop) (fun x => ?_)
      have : 0 < 1 + Real.exp x / ((m : ℝ) + 1) := by positivity
      exact this.ne')
    1 (fun x => by
      have : 0 < 1 + Real.exp x / ((m : ℝ) + 1) := by positivity
      rw [abs_of_pos (by positivity)]
      exact (div_le_one this).2 (le_add_of_nonneg_right (by positivity)))

lemma norm_le_of_real {F : ℝ →ᵇ ℂ} {C : ℝ} (hC : 0 ≤ C) (r : ℝ → ℝ)
    (hF : ∀ x, F x = ((r x : ℝ) : ℂ)) (hr : ∀ x, |r x| ≤ C) : ‖F‖ ≤ C :=
  (BoundedContinuousFunction.norm_le hC).2 fun x => by
    rw [hF, Complex.norm_real, Real.norm_eq_abs]; exact hr x

lemma sig_norm (m : ℕ) : ‖sig m‖ ≤ 1 :=
  norm_le_of_real zero_le_one _ (fun _ => rfl) (fun x => by
    have : 0 < 1 + Real.exp x / ((m : ℝ) + 1) := by positivity
    rw [abs_of_pos (by positivity)]
    exact (div_le_one this).2 (le_add_of_nonneg_right (by positivity)))

lemma tendsto_ofReal_nat {r : ℕ → ℝ} {a : ℝ} (h : Tendsto r atTop (𝓝 a)) :
    Tendsto (fun m => ((r m : ℝ) : ℂ)) atTop (𝓝 (a : ℂ)) :=
  (Complex.continuous_ofReal.tendsto a).comp h

lemma sig_tendsto_real (x : ℝ) :
    Tendsto (fun m : ℕ => 1 / (1 + Real.exp x / ((m : ℝ) + 1))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun m : ℕ => Real.exp x / ((m : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.exp x)
    simpa only [mul_zero, mul_one_div] using this
  have := (h0.const_add 1).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
  simp only [add_zero, inv_one] at this
  simpa only [one_div] using this

lemma sig_tendsto (x : ℝ) : Tendsto (fun m => sig m x) atTop (𝓝 1) := by
  have := tendsto_ofReal_nat (sig_tendsto_real x)
  rw [Complex.ofReal_one] at this
  exact this

lemma bht_eq_sig_mul (m : ℕ) (x : ℝ) : bht m x = sig m x * ((Real.exp (x / 2) : ℝ) : ℂ) := by
  simp only [bht, sig, ofReal'_apply, ← Complex.ofReal_mul]
  congr 1
  ring

lemma bht_tendsto (x : ℝ) :
    Tendsto (fun m => bht m x) atTop (𝓝 ((Real.exp (x / 2) : ℝ) : ℂ)) := by
  simp only [bht_eq_sig_mul]
  simpa using (sig_tendsto x).mul_const (((Real.exp (x / 2) : ℝ) : ℂ))

lemma rho_mul_bht_norm (N m : ℕ) : ‖rho N * bht m‖ ≤ Real.exp (N / 2) := by
  refine norm_le_of_real (Real.exp_pos _).le
    (fun x => Real.exp ((min (N : ℝ) x - x) / 2) *
      (Real.exp (x / 2) / (1 + Real.exp x / ((m : ℝ) + 1))))
    (fun x => by simp [BoundedContinuousFunction.mul_apply, rho, bht]) (fun x => ?_)
  have hd : 1 ≤ 1 + Real.exp x / ((m : ℝ) + 1) := le_add_of_nonneg_right (by positivity)
  rw [abs_of_pos (by positivity)]
  calc Real.exp ((min (N : ℝ) x - x) / 2) *
        (Real.exp (x / 2) / (1 + Real.exp x / ((m : ℝ) + 1)))
      ≤ Real.exp ((min (N : ℝ) x - x) / 2) * Real.exp (x / 2) :=
        mul_le_mul_of_nonneg_left (div_le_self (Real.exp_pos _).le hd) (Real.exp_pos _).le
    _ = Real.exp (min (N : ℝ) x / 2) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (N / 2) := Real.exp_le_exp.mpr (by linarith [min_le_left (N : ℝ) x])

lemma sig_mul_cutoff_norm (m m' : ℕ) : ‖sig m * halfExponentialCutoff m'‖ ≤ (m : ℝ) + 1 := by
  refine norm_le_of_real (by positivity)
    (fun x => 1 / (1 + Real.exp x / ((m : ℝ) + 1)) * Real.exp (min (m' : ℝ) x / 2))
    (fun x => by simp [BoundedContinuousFunction.mul_apply, sig, cutoff_apply]) (fun x => ?_)
  have hd : 0 < 1 + Real.exp x / ((m : ℝ) + 1) := by positivity
  rw [abs_of_pos (by positivity)]
  calc 1 / (1 + Real.exp x / ((m : ℝ) + 1)) * Real.exp (min (m' : ℝ) x / 2)
      ≤ 1 / (1 + Real.exp x / ((m : ℝ) + 1)) * Real.exp (x / 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [min_le_right (m' : ℝ) x]))
          (by positivity)
    _ = Real.exp (x / 2) / (1 + Real.exp x / ((m : ℝ) + 1)) := by ring
    _ ≤ (m : ℝ) + 1 := (abs_le.mp (bht_bound m x)).2

/-- Reader B's truncations define the same graph as the frozen `halfGraph`. -/
lemma B_conv_iff (D : RealSpectralCalculus H) (hΦ : SeqNormal D.calculus) (x w : H) :
    Tendsto (fun n => D.calculus (bht n) x) atTop (𝓝 w) ↔ (x, w) ∈ D.halfGraph := by
  constructor
  · intro hw
    rw [halfGraph_eq D hΦ]
    intro N
    exact calc_eq_of_tendsto D.calculus hΦ bht (rho N) (halfExponentialCutoff N) _ bht_tendsto
      (cutoff_eq_rho_mul N) _ (rho_mul_bht_norm N) hw
  · intro hp
    have heq : ∀ m, D.calculus (bht m) x = D.calculus (sig m) w := fun m =>
      calc_eq_of_tendsto D.calculus hΦ (fun m' => halfExponentialCutoff m') (sig m) (bht m) _
        cutoff_tendsto (bht_eq_sig_mul m) _ (sig_mul_cutoff_norm m) hp
    exact tendsto_of_calc_eq D.calculus hΦ sig bht sig_tendsto sig_norm heq

noncomputable def JB (J : H →ₛₗᵢ[starRingEnd ℂ] H) (hJ : ∀ h, J (J h) = h) : H ≃ₗᵢ⋆[ℂ] H :=
  LinearIsometryEquiv.ofSurjective J (fun y => ⟨J y, hJ y⟩)

/-- Reader B's data give frozen modular data with the same `M`, `ξ`, `J`, calculus. -/
noncomputable def frozenOfB (M : VonNeumannAlgebra H) (ξ : H) (hξ : ‖ξ‖ = 1)
    (hcyc : ReaderB.IsCyclic M ξ) (hsep : ReaderB.IsSeparating M ξ)
    (J : H →ₛₗᵢ[starRingEnd ℂ] H) (fcal : (ℝ → ℂ) → (H →L[ℂ] H))
    (hmod : ReaderB.IsModular M ξ J fcal) : StandardModularData H where
  M := M
  xi := ξ
  norm_xi := hξ
  cyclic := by
    have : {h : H | ∃ a : H →L[ℂ] H, a ∈ M ∧ a ξ = h} = {h : H | ∃ a ∈ M, h = a ξ} := by
      ext h; simp only [Set.mem_setOf_eq]
      exact ⟨fun ⟨a, ha, e⟩ => ⟨a, ha, e.symm⟩, fun ⟨a, ha, e⟩ => ⟨a, ha, e.symm⟩⟩
    rw [this]; exact hcyc
  separating := hsep
  D := DB fcal hmod
  J := JB J hmod.J_invol
  conjugation := hmod.J_invol
  tomita_graph := tomita_graph_of (DB fcal hmod) (seqB fcal hmod) M ξ (JB J hmod.J_invol)
    hmod.J_invol
    (fun a ha => (B_conv_iff (DB fcal hmod) (seqB fcal hmod) _ _).1 (hmod.tomita_sub a ha))
    (fun x q hq => hmod.tomita_core x q ((B_conv_iff (DB fcal hmod) (seqB fcal hmod) _ _).2 hq))

lemma B_unitary {M : VonNeumannAlgebra H} {ξ : H} {J : H →ₛₗᵢ[starRingEnd ℂ] H}
    (fcal : (ℝ → ℂ) → (H →L[ℂ] H)) (hmod : ReaderB.IsModular M ξ J fcal) (t : ℝ) :
    (DB fcal hmod).unitary t = ReaderB.Ut fcal t := by
  show fcal (spectralCharacter t : ℝ → ℂ) = fcal _
  congr 1
  funext u
  show Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) = _
  congr 1
  push_cast
  ring

lemma B_support_iff {M : VonNeumannAlgebra H} {ξ : H} {J : H →ₛₗᵢ[starRingEnd ℂ] H}
    (fcal : (ℝ → ℂ) → (H →L[ℂ] H)) (hmod : ReaderB.IsModular M ξ J fcal) (h : H) (a b : ℝ) :
    (DB fcal hmod).HasSpectralSupport (Icc a b) h ↔ ReaderB.SpectralSupportIn fcal h a b := by
  constructor
  · intro hs f hf hv
    obtain ⟨hcont, C, hC⟩ := hf
    exact hs (BoundedContinuousFunction.ofNormedAddCommGroup f hcont C hC) hv
  · intro hs f hv
    exact hs f (isBC_coe f) hv

/-- Reader B's `rec:bounded`: closed from `OAI.BoundedRecovery.bounded_recovery`. -/
theorem closure_B_readingRecBounded : type_of% @ReaderB.readingRecBounded := by
  intro H _ _ _ M ξ hξ hcyc hsep _ _ J fcal hmod hcent ω hω T s δ hδpos hδ h hunit hsupp L hL
    hpos
  have hU : ∀ t, (frozenOfB M ξ hξ hcyc hsep J fcal hmod).D.unitary t = ReaderB.Ut fcal t :=
    B_unitary fcal hmod
  have hscalar : (frozenOfB M ξ hξ hcyc hsep J fcal hmod).ScalarCentralizer := by
    intro a ha hfix
    have hc : a ∈ ReaderB.centralizer M fcal := ⟨ha, fun t => by
      have := hfix t
      simpa only [StandardModularData.sigma, ReaderB.sigma, hU] using this⟩
    rw [hcent] at hc
    obtain ⟨c, hc⟩ := hc
    exact ⟨c, hc.symm⟩
  obtain ⟨c, hc, hfr⟩ := hpos
  have hpositive := hpositive_of (frozenOfB M ξ hξ hcyc hsep J fcal hmod) ω T h hunit L
    (fun n => by
      refine (hL n).2.2.congr (fun k => ?_)
      simp only [symmetricAverage, one_div, hU]) ⟨c, hc, hfr⟩
  obtain ⟨nj, hnj, v, C, η, hη, hv⟩ := bounded_recovery (frozenOfB M ξ hξ hcyc hsep J fcal hmod)
    hscalar ω (le_atTop_of_le_cofinite ω hω) T s δ hδpos hδ h hunit
    (fun n => (B_support_iff fcal hmod _ _ _).2 (hsupp n)) hpositive
  exact ⟨nj, hnj, v, C, η, hη, fun j =>
    ⟨(hv j).1, (hv j).2.1, (hv j).2.2.1, (B_support_iff fcal hmod _ _ _).1 (hv j).2.2.2⟩⟩

end ReaderBBridge

/-! ## The frozen mean is never junk for the frozen integrand -/

section Mean

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a bounded `f`, the averages converge along any ultrafilter, so `fixedMean` (a
`limUnder`) is the genuine `ω`-limit. -/
lemma fixedMean_tendsto (omega : Ultrafilter ℕ) {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ t, |f t| ≤ C) :
    Tendsto (symmetricAverage f) (omega : Filter ℕ) (𝓝 (fixedMean omega f)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds
    (Ultrafilter.map (symmetricAverage f) omega) (by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      exact univ_mem' (fun k => abs_le.mp (abs_symmetricAverage_le hC hf k)))
  exact ⟨x, by rwa [Ultrafilter.coe_map] at hx⟩

/-- The frozen integrand `t ↦ ‖T (U_t x)‖²` (`‖x‖ = 1`): `fixedMean` is its genuine `ω`-limit. -/
lemma frozen_fixedMean_tendsto (S : StandardModularData H) (omega : Ultrafilter ℕ)
    (T : H →L[ℂ] H) {x : H} (hx : ‖x‖ = 1) :
    Tendsto (symmetricAverage (fun t => ‖T (S.D.unitary t x)‖ ^ 2)) (omega : Filter ℕ)
      (𝓝 (fixedMean omega (fun t => ‖T (S.D.unitary t x)‖ ^ 2))) :=
  fixedMean_tendsto omega (by positivity) (integrand_bound S.D T hx)

/-- The frozen `limsup` hypothesis from "frequently, some genuine `ω`-limit of the averages is
`≥ ε > 0`". -/
lemma hpositive_of_freq (S : StandardModularData H) (omega : Ultrafilter ℕ) (T : H →L[ℂ] H)
    (h : ℕ → H) (hunit : ∀ n, ‖h n‖ = 1)
    (hfr : ∃ ε > 0, ∃ᶠ n in atTop, ∃ v : ℝ,
      Tendsto (symmetricAverage (fun t => ‖T (S.D.unitary t (h n))‖ ^ 2)) (omega : Filter ℕ)
        (𝓝 v) ∧ ε ≤ v) :
    0 < Filter.limsup
      (fun n => fixedMean omega (fun t => ‖T (S.D.unitary t (h n))‖ ^ 2)) atTop := by
  obtain ⟨ε, hε, hfr⟩ := hfr
  refine hpositive_of S omega T h hunit _ (fun n => frozen_fixedMean_tendsto S omega T (hunit n))
    ⟨ε, hε, hfr.mono fun n hn => ?_⟩
  obtain ⟨v, hv, hεv⟩ := hn
  exact hεv.trans (le_of_eq (tendsto_nhds_unique hv
    (frozen_fixedMean_tendsto S omega T (hunit n))))

/-- The frozen Tomita graph pins `D`: a frozen calculus that is evaluation at a point `c`
(`D = c`, so `Δ^{1/2} = e^{c/2}`) forces `c = 0`. (Contrast with reader C, whose `tomita` field
constrains nothing, `readerC_tomita_vacuous`.) -/
theorem frozen_tomita_pins_D (S : StandardModularData H) (c : ℝ)
    (hc : ∀ f, S.D.calculus f = algebraMap ℂ (H →L[ℂ] H) (f c)) : c = 0 := by
  have h1 : (S.xi, S.xi) ∈
      closure {p : H × H | ∃ a : H →L[ℂ] H, a ∈ S.M ∧ p = (a S.xi, (star a) S.xi)} :=
    subset_closure ⟨1, one_mem _, by simp⟩
  rw [S.tomita_graph] at h1
  obtain ⟨q, hq, hxq⟩ := h1
  have hxq' : S.xi = S.J q := hxq
  have hq' : Tendsto (fun n : ℕ => S.D.calculus (halfExponentialCutoff n) S.xi) atTop
      (𝓝 (((Real.exp (c / 2) : ℝ) : ℂ) • S.xi)) := by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge c
    filter_upwards [eventually_ge_atTop N] with n hn
    have : c ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
    rw [hc, cutoff_apply, min_eq_right this, Algebra.algebraMap_eq_smul_one,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
  have hq2 : Tendsto (fun n : ℕ => S.D.calculus (halfExponentialCutoff n) S.xi) atTop (𝓝 q) :=
    hq
  have hqe : q = _ := tendsto_nhds_unique hq2 hq'
  have hn : ‖S.J q‖ = ‖q‖ := S.J.norm_map q
  rw [← hxq', hqe, norm_smul, S.norm_xi, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at hn
  have := Real.exp_eq_one_iff _ |>.mp hn.symm
  linarith

end Mean

/-! ## Reader C -/

section ReaderCBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Reader C's `tomita` field constrains nothing: for every `M`, `ξ` and involutive `J` some
`Dsq` satisfies it, and `Dsq` is not linked to `Fcal` by any field. So reader C's `D` is not
the modular generator of `(M, ξ)`, and reader C's `ergodic` is not the frozen `ScalarCentralizer`
of the modular group. -/
theorem readerC_tomita_vacuous (M : Set (H →L[ℂ] H)) (ξ : H) (J : H → H)
    (hJ : ∀ x, J (J x) = x) :
    ∃ Dsq : Set (H × H), closure {p : H × H | ∃ a ∈ M, p = (a ξ, (star a) ξ)} =
      {p | ∃ y, (p.1, y) ∈ Dsq ∧ p.2 = J y} := by
  refine ⟨{p : H × H | (p.1, J p.2) ∈ closure {p : H × H | ∃ a ∈ M, p = (a ξ, (star a) ξ)}}, ?_⟩
  ext p
  constructor
  · intro hp
    refine ⟨J p.2, ?_, (hJ _).symm⟩
    show (p.1, J (J p.2)) ∈ closure {p : H × H | ∃ a ∈ M, p = (a ξ, (star a) ξ)}
    rw [hJ]
    exact hp
  · rintro ⟨y, hy, h2⟩
    have hy' : (p.1, J y) ∈ closure {p : H × H | ∃ a ∈ M, p = (a ξ, (star a) ξ)} := hy
    rw [← h2] at hy'
    exact hy'

/-- Reader C's uniform probability on `[-k, k]` integrates to the frozen symmetric average. -/
lemma unifMeas_integral (f : ℝ → ℝ) (k : ℕ) (hk : k ≠ 0) :
    ∫ t, f t ∂(ReaderC.unifMeas k) = symmetricAverage f k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  unfold symmetricAverage
  rw [intervalIntegral.integral_of_le (by linarith),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  unfold ReaderC.unifMeas
  rw [if_neg hk, MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, one_div]

/-- The bridge reader C's reading needs (from C's data, frozen data with the same algebra,
vector, unitary group and spectral supports). Not provable: C's `Dsq` is free
(`readerC_tomita_vacuous`) and C's `Fcal` has no normality, so C's `U_t` need not be the
modular group of `(M, ξ)` (see the module doc). -/
def BridgeC (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Prop :=
  ∀ S : ReaderC.StdForm H, S.ergodic → ∃ S' : StandardModularData H,
    (∀ a, a ∈ S'.M ↔ a ∈ S.M) ∧ S'.xi = S.ξ ∧ (∀ t, S'.D.unitary t = S.U t) ∧
      (∀ (h : H) (I : Set ℝ), S'.D.HasSpectralSupport I h ↔ S.SpecSuppIn h I)

/-- Reader C's `rec:bounded`, modulo `BridgeC` (everything else is bridged: free ultrafilter,
mean, `limsup`, centralizer, supports). -/
theorem closure_C_reader_bounded_recovery_of_bridge (hB : BridgeC H) :
    type_of% (@ReaderC.reader_bounded_recovery H _ _ _) := by
  intro S hM ω hω T s δ hδ hδlim h hunit hsupp hlim
  obtain ⟨S', hMeq, hxi, hU, hsp⟩ := hB S hM
  have hscalar : S'.ScalarCentralizer := by
    intro a ha hfix
    have hc : a ∈ S.centralizer := ⟨(hMeq a).1 ha, fun t => by
      have := hfix t
      simpa only [StandardModularData.sigma, ReaderC.StdForm.sigma, hU] using this⟩
    have hM' : S.centralizer = {a | ∃ c : ℂ, a = c • (1 : H →L[ℂ] H)} := hM
    rw [hM'] at hc
    exact hc
  have hfree : (ω : Filter ℕ) ≤ atTop := (le_atTop_iff_free ω).2 hω
  obtain ⟨c, hc, hfr⟩ := hlim
  have hpositive := hpositive_of_freq S' ω T h hunit ⟨c, hc, hfr.mono fun n hn => by
    obtain ⟨v, hv, hcv⟩ := hn
    refine ⟨v, ?_, hcv.le⟩
    have hv2 := hv.2
    refine hv2.congr' (mem_of_superset (hω 0) (fun k hk => ?_))
    have hk' : k ≠ 0 := Set.mem_compl_singleton_iff.mp hk
    show _ = symmetricAverage _ k
    rw [unifMeas_integral _ k hk']
    simp only [hU]⟩
  obtain ⟨nj, hnj, v, C, η, hη, hv⟩ := bounded_recovery S' hscalar ω hfree T s δ hδ hδlim h hunit
    (fun n => (hsp _ _).2 (hsupp n)) hpositive
  rw [hxi] at hv
  exact ⟨nj, hnj, v, C, η, hη, fun j =>
    ⟨(hMeq _).1 (hv j).1, (hv j).2.1, (hv j).2.2.1, (hsp _ _).1 (hv j).2.2.2⟩⟩

end ReaderCBridge

/-! ## Auditing the frozen statement: it is satisfiable, hence not vacuous -/

section Example

/-- Evaluation at `c` as a bounded continuous calculus (`D = c`). -/
noncomputable def evalCalc (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (c : ℝ) : (ℝ →ᵇ ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun f := algebraMap ℂ (H →L[ℂ] H) (f c)
  map_one' := by simp
  map_mul' f g := by simp
  map_zero' := by simp
  map_add' f g := by simp
  commutes' r := by simp
  map_star' f := by
    show algebraMap ℂ (H →L[ℂ] H) (star (f c)) = star (algebraMap ℂ (H →L[ℂ] H) (f c))
    exact algebraMap_star_comm _

lemma clm_eq_smul_one (a : ℂ →L[ℂ] ℂ) : a = a 1 • (1 : ℂ →L[ℂ] ℂ) :=
  ContinuousLinearMap.ext_ring (by simp)

lemma clm_comm (a b : ℂ →L[ℂ] ℂ) : a * b = b * a := by
  rw [clm_eq_smul_one a, clm_eq_smul_one b]
  simp only [smul_mul_smul, mul_one, mul_comm]

/-- All operators on `ℂ`, as a von Neumann algebra. -/
noncomputable def topVN : VonNeumannAlgebra ℂ where
  toStarSubalgebra := ⊤
  centralizer_centralizer' := by
    have hU : ∀ S : Set (ℂ →L[ℂ] ℂ), Set.centralizer S = Set.univ := fun S =>
      Set.eq_univ_of_forall fun c => Set.mem_centralizer_iff.2 fun m _ => clm_comm m c
    rw [hU]
    rfl

lemma mem_topVN (a : ℂ →L[ℂ] ℂ) : a ∈ topVN := Set.mem_univ a

/-- Complex conjugation as an antiunitary of `ℂ`. -/
noncomputable def conjJ : ℂ ≃ₗᵢ⋆[ℂ] ℂ where
  toLinearEquiv := starLinearEquiv ℂ
  norm_map' z := by simp

lemma conjJ_apply (z : ℂ) : conjJ z = (starRingEnd ℂ) z := rfl

lemma star_clm_apply_one (a : ℂ →L[ℂ] ℂ) : (star a) 1 = (starRingEnd ℂ) (a 1) := by
  conv_lhs => rw [clm_eq_smul_one a]
  simp [star_smul]

/-- `H = ℂ`, `M = B(ℂ)`, `ξ = 1`, `D` = evaluation at `0`, `J` = complex conjugation. -/
noncomputable def exampleData : StandardModularData ℂ where
  M := topVN
  xi := 1
  norm_xi := by simp
  cyclic := by
    have : {h : ℂ | ∃ a : ℂ →L[ℂ] ℂ, a ∈ topVN ∧ a 1 = h} = Set.univ :=
      Set.eq_univ_of_forall fun h => ⟨h • 1, mem_topVN _, by simp⟩
    rw [this]; exact dense_univ
  separating a _ ha := ContinuousLinearMap.ext_ring (by simpa using ha)
  D := ⟨evalCalc ℂ 0, by
    have : {h : ℂ | ∃ f : ℝ →ᵇ ℂ, HasCompactSupport (f : ℝ → ℂ) ∧ ∃ k : ℂ, evalCalc ℂ 0 f k = h}
        = Set.univ :=
      Set.eq_univ_of_forall fun h => ⟨bump 0, bump_hasCompactSupport 0, h, by
        have hb : bump 0 0 = 1 := by
          show ((max 0 (min 1 (((0 : ℕ) : ℝ) + 1 - |(0 : ℝ)|)) : ℝ) : ℂ) = 1
          norm_num
        show algebraMap ℂ (ℂ →L[ℂ] ℂ) (bump 0 0) h = h
        rw [hb, map_one, ContinuousLinearMap.one_apply]⟩
    rw [this]; exact dense_univ⟩
  J := conjJ
  conjugation z := by simp [conjJ_apply]
  tomita_graph := by
    have hG : {p : ℂ × ℂ | ∃ a : ℂ →L[ℂ] ℂ, a ∈ topVN ∧ p = (a 1, (star a) 1)} =
        {p | p.2 = (starRingEnd ℂ) p.1} := by
      ext p
      constructor
      · rintro ⟨a, -, rfl⟩
        exact star_clm_apply_one a
      · intro hp
        refine ⟨p.1 • 1, mem_topVN _, Prod.ext (by simp) ?_⟩
        rw [star_clm_apply_one, hp]
        simp
    have hcut : ∀ n : ℕ, halfExponentialCutoff n 0 = 1 := fun n => by
      rw [cutoff_apply, min_eq_right (Nat.cast_nonneg n)]
      simp
    have hcl : IsClosed {p : ℂ × ℂ | p.2 = (starRingEnd ℂ) p.1} :=
      isClosed_eq continuous_snd (Complex.continuous_conj.comp continuous_fst)
    rw [hG, hcl.closure_eq]
    ext p
    simp only [Set.mem_setOf_eq, RealSpectralCalculus.halfGraph]
    constructor
    · intro hp
      refine ⟨p.1, ?_, by rw [hp, conjJ_apply]⟩
      show Tendsto (fun n : ℕ => evalCalc ℂ 0 (halfExponentialCutoff n) p.1) atTop (𝓝 p.1)
      simp only [evalCalc, StarAlgHom.coe_mk', AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, hcut, map_one, ContinuousLinearMap.one_apply]
      exact tendsto_const_nhds
    · rintro ⟨q, hq, h2⟩
      have hq' : Tendsto (fun n : ℕ => evalCalc ℂ 0 (halfExponentialCutoff n) p.1) atTop (𝓝 q) :=
        hq
      have hc : (fun n : ℕ => evalCalc ℂ 0 (halfExponentialCutoff n) p.1) = fun _ => p.1 := by
        funext n
        show algebraMap ℂ (ℂ →L[ℂ] ℂ) (halfExponentialCutoff n 0) p.1 = p.1
        rw [hcut, map_one, ContinuousLinearMap.one_apply]
      rw [hc, tendsto_const_nhds_iff] at hq'
      rw [h2, conjJ_apply, hq']

lemma exampleData_scalar : exampleData.ScalarCentralizer := fun a _ _ => ⟨a 1, clm_eq_smul_one a⟩

lemma exampleData_unitary (t : ℝ) (z : ℂ) : exampleData.D.unitary t z = z := by
  show algebraMap ℂ (ℂ →L[ℂ] ℂ) (spectralCharacter t 0) z = z
  have : spectralCharacter t 0 = 1 := by
    show Complex.exp (((t * 0 : ℝ) : ℂ) * Complex.I) = 1
    simp
  rw [this, map_one, ContinuousLinearMap.one_apply]

/-- Every hypothesis of the frozen `bounded_recovery` holds simultaneously (on `exampleData`,
`T = 1`, `s = 0`, `δ_n = 1/(n+1)`, `h_n = 1`, `ω` the hyperfilter): the theorem is not vacuous. -/
theorem frozen_hypotheses_satisfiable :
    ∃ (S : StandardModularData ℂ) (omega : Ultrafilter ℕ) (T : ℂ →L[ℂ] ℂ) (s : ℝ)
      (delta : ℕ → ℝ) (h : ℕ → ℂ), S.ScalarCentralizer ∧ (omega : Filter ℕ) ≤ atTop ∧
      (∀ n, 0 < delta n) ∧ Tendsto delta atTop (𝓝 0) ∧ (∀ n, ‖h n‖ = 1) ∧
      (∀ n, S.D.HasSpectralSupport (Icc (s - delta n) (s + delta n)) (h n)) ∧
      0 < Filter.limsup
        (fun n => fixedMean omega (fun t => ‖T (S.D.unitary t (h n))‖ ^ 2)) atTop := by
  have hfree : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop :=
    le_atTop_of_le_cofinite _ hyperfilter_le_cofinite
  refine ⟨exampleData, hyperfilter ℕ, 1, 0, fun n => 1 / ((n : ℝ) + 1), fun _ => 1,
    exampleData_scalar, hfree, fun n => by positivity, tendsto_one_div_add_atTop_nhds_zero_nat,
    fun _ => by simp, fun n f hf => ?_, ?_⟩
  · have h0 : f 0 = 0 := hf 0 ⟨by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith, by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith⟩
    show algebraMap ℂ (ℂ →L[ℂ] ℂ) (f 0) 1 = 0
    rw [h0, map_zero, ContinuousLinearMap.zero_apply]
  · refine hpositive_of exampleData _ 1 _ (fun _ => by simp) (fun _ => 1) (fun n => ?_)
      ⟨1, one_pos, Eventually.frequently (Eventually.of_forall fun _ => le_rfl)⟩
    simp only [exampleData_unitary, ContinuousLinearMap.one_apply, norm_one, one_pow]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hfree (eventually_ge_atTop 1)] with k hk
    have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [symmetricAverage, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    field_simp
    ring

end Example

end BicentralClosure

#print axioms BicentralClosure.closure_A_reading_bounded_recovery
#print axioms BicentralClosure.closure_B_readingRecBounded
#print axioms BicentralClosure.closure_C_reader_bounded_recovery_of_bridge
#print axioms BicentralClosure.readerC_tomita_vacuous
#print axioms BicentralClosure.frozen_tomita_pins_D
#print axioms BicentralClosure.frozen_hypotheses_satisfiable
#print axioms BicentralClosure.frozen_fixedMean_tendsto
#print axioms BicentralClosure.le_atTop_iff_free
#print axioms BicentralClosure.halfGraph_isClosed
#print axioms BicentralClosure.B_conv_iff
