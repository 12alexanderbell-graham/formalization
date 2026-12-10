import Readings.harmonicdim
import OAI.Geometry.HarmonicGrowth.Main
-- Run 2026-12-10T0428Z: verbatim copy of runs/2026-12-03T0628Z/O/harmonicdim/closure/Closure.lean with the comparator challenge import replaced by
-- OpenAI's library module (which restates the challenge's declarations; compare_decls matched them), so that
-- library theorems can be used alongside it (a module cannot import both).

/-!
# Closure of family `harmonicdim` (challenge `HarmonicGrowth`, scope document 361), run 2026-12-03T0628Z

Frozen theorem used everywhere: `OAI.HarmonicCounterexample.main : MainClaim` (an existential over
`n`, `k`, `g`). No `sorry`, no `axiom`; the readings that need a fact the frozen statement does not
give are proved modulo a named `Prop` hypothesis (status (c)), so the next run can attack it.

## Named missing bridges (c)
* `DivergenceFormBridge`: readers B and C write Δ_g in divergence form
  `(det g)^{-1/2} ∂_i((det g)^{1/2} g^{ij} ∂_j u)`; frozen `laplaceBeltrami` is `g^{ij}(∂_i∂_j u - Γ^k_{ij}∂_k u)`.
  Equal for smooth `g`, `u` by Jacobi's formula `∂_i log √det g = Γ^k_{ik}` and
  `∂_i g^{ij} = -g^{ia}(∂_i g_{ab}) g^{bj}`. Mathlib has no derivative of `Matrix.det` (Jacobi) and no
  coordinate derivative of a matrix-valued inverse. Everything else needed is proved here
  (smoothness of `det g`, of `(g x)⁻¹` entries, of the Christoffel symbols and of the flux).
* `EuclideanRankBoundA`: `hdim (gEucl n) k ≤ euclideanDimension n k` (the `≤` half of reader A's own
  `reading_euclidean_comparator`, proved to imply it: `euclideanRankBoundA_of_reading`). The frozen
  claim compares with the printed count, reader A with `h_k(ℝⁿ, g_E)`; the bridge is the classical
  Liouville-type theorem (polynomial-growth harmonic functions on ℝⁿ are harmonic polynomials).
* `HarmonicPolyRankBound`: rank of the real harmonic polynomials of degree `≤ k` is `≤` the printed
  count (surjectivity of the Laplacian `P_k → P_{k-2}`); reader A's abstract readings compare with it.
* `MainClaimAt 16 50000`: the frozen body at `n = 16`, `k = 50000` (`mainClaim_iff` proves
  `MainClaim ↔ ∃ n k, Even n ∧ 8 ≤ n ∧ 2 ≤ k ∧ MainClaimAt n k`). No frozen statement fixes `n`, `k`.

## Links, reader theorem → frozen theorem used / gap
Reader A (carrier `EuclideanSpace`, transported by `Lq := PiLp.continuousLinearEquiv`; Lebesgue
measure by `EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp`):
* `reading_thm_main` → `main` + `EuclideanRankBoundA`: `closure_A_reading_thm_main`.
* `reading_choices_16_50000` → `MainClaimAt 16 50000` + `EuclideanRankBoundA`.
* `reading_abstract_sentence1`, `reading_abstract_sentences12_without_tangent_cones` → `main` +
  `HarmonicPolyRankBound`.
* `reading_euclidean_comparator`: no frozen statement (classical Euclidean count; 361 compares with
  "the Euclidean count", so the substitution of the count for `h_k(g_E)` is disclosed).
Reader B (`EuclideanSpace`, partials by `deriv` along coordinate lines, proved equal to the frozen
`coordDeriv` on differentiable maps: `B_pd`):
* `readingMain`, `readingAbstract` → `main` + `DivergenceFormBridge`.
* `reading_n16_k50000` → `MainClaimAt 16 50000` + `DivergenceFormBridge`.
* `readingEuclideanCount`: no frozen statement (as above).
Reader C (same carrier and partials as the frozen file):
* `reader_main`, `reader_abstract` → `main` + `DivergenceFormBridge`.
* `reader_n16_k50000` → `MainClaimAt 16 50000` + `DivergenceFormBridge`.
* `reader_euclid_comparator`: no frozen statement (as above).
Tangent-cone clauses: no reader states them; 361 excludes them ("Separate tangent-cone and
cone-spectrum conclusions are not included"): disclosed. `n = 16`, `k = 50000`: 361 says "The
construction uses dimension 16 and degree 50000", disclosed as a fact about the construction, not
certified by the existential frozen statement.

## Bridges proved (definitions)
Christoffel symbols: identical formula, frozen `christoffel g x k i j` = C's `christoffel G k i j x`
(defeq) = A's/B's after transport. Ricci: `ricci_eq_A` rewrites the frozen tensor into readers' A/C
layout `∂_kΓ^k_ij - ∂_jΓ^k_ik + Γ^k_kl Γ^l_ij - Γ^k_jl Γ^l_ik` using `christoffel_symm` (symmetry of
`g` from `PosDef`); B's `R_jk` matches with the same sign convention (`B_Ric`). Laplacian: A's trace
form equals the frozen one after transport (`A_laplace`). Distance: equal sets of lengths
(`C_dist`, `A_dist`, `B_dist`; quadratic form `v ⬝ᵥ g v` = `∑∑ g_ij v_i v_j`). Completeness: frozen
ε-form gives readers' ε-form and `Tendsto … (𝓝 0)` form (`distance_nonneg`). Volume: equal ball
volumes; `omega n` = Lebesgue measure of the `EuclideanSpace` unit ball (`omega_eq`), positive and
finite; C's real-valued ratio with finite balls (`ballVolume_ne_top`, `tendsto_ratio_toReal`); B's
`ofReal R ^ n * ω` reordering. Dimension: `LinearIndependent` family composed with `Lq`
(`linIndep_comp`); `Module.rank` of a span is `≥ N` given `N` independent members
(`card_le_rank_span`). Frozen `HarmonicGrowth` (C^∞, `0 ≤ C`) implies the readers' (C², any C).

## Auditor findings on the frozen statement
* `euclideanDimension n k` is the printed count with no ℕ-truncation for `n, k ≥ 1`
  (`euclideanDimension_succ_succ`), equals `C(n+k,k) - C(n+k-2,k-2)` = dim of harmonic polynomials
  of degree `≤ k` (`euclideanDimension_add_choose`), and gives `2k+1` for `n = 2`.
* `distance` is not degenerate: the set of lengths is nonempty (affine segment), bounded below by 0,
  `distance` is its genuine greatest lower bound (`distance_isGLB`), and the length integrand of a
  `C¹` curve is continuous, hence interval integrable (`pathLength_intervalIntegrable`); `deriv` of
  a `C¹` curve is a genuine derivative.
* `PositiveSubunitAVR` forces every ball to have finite volume (`ballVolume_ne_top`).
* The frozen claim replaces `h_k(ℝⁿ, g_E)` by the printed count (see `EuclideanRankBoundA`).
-/

namespace HarmonicdimClosure

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal
open OAI.HarmonicCounterexample

variable {n : ℕ}


/-! ## Frozen side: elementary facts -/

theorem coeff_symm (g : SmoothMetric n) (x : Space n) (i j : Fin n) :
    g.coeff x i j = g.coeff x j i := by
  simpa using ((g.positive x).1.apply i j).symm

theorem christoffel_symm (g : SmoothMetric n) (x : Space n) (k i j : Fin n) :
    christoffel g x k i j = christoffel g x k j i := by
  unfold christoffel
  have h : (fun y => g.coeff y i j) = fun y => g.coeff y j i :=
    funext fun y => coeff_symm g y i j
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem pathLength_nonneg (g : SmoothMetric n) (γ : ℝ → Space n) : 0 ≤ pathLength g γ :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _

theorem distance_nonneg (g : SmoothMetric n) (x y : Space n) : 0 ≤ distance g x y :=
  Real.sInf_nonneg fun _ ⟨γ, _, _, _, hL⟩ => hL ▸ pathLength_nonneg g γ

/-- Auditor: the set of lengths in `distance` is nonempty (affine segment). -/
theorem distance_set_nonempty (g : SmoothMetric n) (x y : Space n) :
    {L : ℝ | ∃ γ : ℝ → Space n,
      ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧ L = pathLength g γ}.Nonempty :=
  ⟨_, fun t => x + t • (y - x), contDiff_const.add (contDiff_id.smul contDiff_const),
    by simp, by simp, rfl⟩

/-- Auditor: the length integrand of a `C¹` curve is continuous, so `pathLength` is a genuine
integral (no non-integrable junk). -/
theorem pathLength_integrand_continuous (g : SmoothMetric n) {γ : ℝ → Space n}
    (hγ : ContDiff ℝ 1 γ) :
    Continuous fun t => Real.sqrt
      (∑ i, ∑ j, g.coeff (γ t) i j * deriv γ t i * deriv γ t j) := by
  have hd : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hg : ∀ i j, Continuous fun t => g.coeff (γ t) i j :=
    fun i j => (g.smooth i j).continuous.comp hγ.continuous
  have hdi : ∀ i, Continuous fun t => deriv γ t i := fun i => (continuous_apply i).comp hd
  refine Real.continuous_sqrt.comp ?_
  refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
  exact ((hg i j).mul (hdi i)).mul (hdi j)

theorem pathLength_intervalIntegrable (g : SmoothMetric n) {γ : ℝ → Space n}
    (hγ : ContDiff ℝ 1 γ) :
    IntervalIntegrable (fun t => Real.sqrt
      (∑ i, ∑ j, g.coeff (γ t) i j * deriv γ t i * deriv γ t j)) volume 0 1 :=
  (pathLength_integrand_continuous g hγ).intervalIntegrable _ _

/-- Auditor: `distance` is the genuine infimum (greatest lower bound) of the lengths. -/
theorem distance_isGLB (g : SmoothMetric n) (x y : Space n) :
    IsGLB {L : ℝ | ∃ γ : ℝ → Space n,
      ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧ L = pathLength g γ} (distance g x y) :=
  isGLB_csInf (distance_set_nonempty g x y)
    ⟨0, fun _ ⟨γ, _, _, _, hL⟩ => hL ▸ pathLength_nonneg g γ⟩

/-- Auditor: `euclideanDimension` without natural subtraction. -/
theorem euclideanDimension_succ_succ (a b : ℕ) :
    euclideanDimension (a + 1) (b + 1) = (a + b + 1).choose (b + 1) + (a + b).choose b := by
  unfold euclideanDimension
  rw [show a + 1 + (b + 1) - 1 = a + b + 1 by omega, show a + 1 + (b + 1) - 2 = a + b by omega,
    show b + 1 - 1 = b by omega]

/-- Auditor: for `n ≥ 1`, `k ≥ 2` the count is `dim P_k - dim P_{k-2}`, the dimension of the
harmonic polynomials of degree `≤ k` in `n` variables (`dim P_k = C(n+k, k)`). -/
theorem euclideanDimension_add_choose (a b : ℕ) :
    euclideanDimension (a + 1) (b + 2) + (a + b + 1).choose b = (a + b + 3).choose (b + 2) := by
  rw [show b + 2 = (b + 1) + 1 by rfl, euclideanDimension_succ_succ]
  obtain ⟨c, hc⟩ : ∃ c, c = a + b + 1 := ⟨_, rfl⟩
  rw [show a + (b + 1) + 1 = c + 1 by omega, show a + (b + 1) = c by omega,
    show a + b + 3 = c + 1 + 1 by omega, ← hc, Nat.choose_succ_succ' (c + 1) (b + 1),
    Nat.choose_succ_succ' c b]
  ring

/-- Auditor sanity: in dimension two the count is `2k + 1`. -/
theorem euclideanDimension_two (b : ℕ) : euclideanDimension 2 (b + 1) = 2 * (b + 1) + 1 := by
  rw [euclideanDimension_succ_succ, show 1 + b + 1 = (b + 1) + 1 by omega,
    Nat.choose_succ_self_right, show 1 + b = b + 1 by omega, Nat.choose_succ_self_right]
  ring



/-! ## Smoothness of the frozen coefficients -/

theorem contDiff_det' {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Matrix (Fin m) (Fin m) ℝ} (h : ∀ i j, ContDiff ℝ ∞ fun x => M x i j) :
    ContDiff ℝ ∞ fun x => (M x).det := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => h _ _)

theorem det_pos' (g : SmoothMetric n) (x : Space n) : 0 < (g.coeff x).det :=
  (g.positive x).det_pos

theorem contDiff_inv_entry (g : SmoothMetric n) (i j : Fin n) :
    ContDiff ℝ ∞ fun x => (g.coeff x)⁻¹ i j := by
  simp only [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine ((contDiff_det' g.smooth).inv fun x => (det_pos' g x).ne').mul (contDiff_det' fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiff_const
  · exact g.smooth a b

theorem contDiff_coordDeriv {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin n) :
    ContDiff ℝ ∞ (coordDeriv i f) :=
  (contDiff_infty_iff_fderiv.1 hf).2.clm_apply contDiff_const

theorem contDiff_christoffel (g : SmoothMetric n) (k i j : Fin n) :
    ContDiff ℝ ∞ fun x => christoffel g x k i j := by
  unfold christoffel
  refine contDiff_const.mul (ContDiff.sum fun l _ => (contDiff_inv_entry g k l).mul ?_)
  exact ((contDiff_coordDeriv (g.smooth j l) i).add (contDiff_coordDeriv (g.smooth i l) j)).sub
    (contDiff_coordDeriv (g.smooth i j) l)

theorem contDiff_sqrt_det (g : SmoothMetric n) :
    ContDiff ℝ ∞ fun x => Real.sqrt (g.coeff x).det :=
  (contDiff_det' g.smooth).sqrt fun x => (det_pos' g x).ne'

/-- The flux `√det g · ∑_j g^{ij} ∂_j u` of a smooth `u` is smooth. -/
theorem contDiff_flux (g : SmoothMetric n) {u : Space n → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin n) :
    ContDiff ℝ ∞ fun y => Real.sqrt (g.coeff y).det * ∑ j, (g.coeff y)⁻¹ i j * coordDeriv j u y :=
  (contDiff_sqrt_det g).mul
    (ContDiff.sum fun j _ => (contDiff_inv_entry g i j).mul (contDiff_coordDeriv hu j))

/-! ## The missing bridge (c): divergence form of the Laplace–Beltrami operator

Readers B and C write `Δ_g u = (det g)^{-1/2} ∂_i ((det g)^{1/2} g^{ij} ∂_j u)`; the frozen
`laplaceBeltrami` is the trace of the covariant Hessian `g^{ij}(∂_i∂_j u - Γ^k_{ij} ∂_k u)`.
They agree for smooth `g`, `u` by Jacobi's formula `∂_i log √det g = Γ^k_{ik}` together with
`∂_i g^{ij} = -g^{ia} ∂_i g_{ab} g^{bj}`. Mathlib has no derivative of `Matrix.det` (Jacobi's
formula) and no coordinate formula for the derivative of a matrix-valued inverse, so the
identity is recorded here as a named `Prop`, and readers B and C are proved modulo it. -/
def DivergenceFormBridge : Prop :=
  ∀ (n : ℕ) (g : SmoothMetric n) (u : Space n → ℝ), ContDiff ℝ ∞ u → ∀ x : Space n,
    (1 / Real.sqrt (g.coeff x).det) *
      ∑ i, coordDeriv i (fun y => Real.sqrt (g.coeff y).det *
        ∑ j, (g.coeff y)⁻¹ i j * coordDeriv j u y) x
    = laplaceBeltrami g u x

/-! ## Euclidean unit ball -/

/-- The ball in `EuclideanSpace` is the sum-of-squares ball of the coordinates. -/
theorem ball_eq_preimage :
    Metric.ball (0 : EuclideanSpace ℝ (Fin n) ) 1 =
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹' {x : Space n | (∑ i, x i ^ 2) < 1} := by
  ext x
  simp only [Metric.mem_ball, dist_zero_right, Set.mem_preimage, Set.mem_setOf_eq,
    EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  rw [Real.sqrt_lt' one_pos, one_pow]
  rfl

theorem omega_eq : omega n = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [ball_eq_preimage,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage_equiv]
  rfl

theorem omega_ne_zero : omega n ≠ 0 := by
  rw [omega_eq]; exact (Metric.measure_ball_pos volume _ one_pos).ne'

theorem omega_ne_top : omega n ≠ ⊤ := by
  rw [omega_eq]; exact measure_ball_lt_top.ne

/-! ## Consequences of the frozen volume-ratio clause -/

theorem ballVolume_mono (g : SmoothMetric n) {R R' : ℝ} (h : R ≤ R') :
    ballVolume g R ≤ ballVolume g R' :=
  lintegral_mono_set fun _ (hx : distance g 0 _ < R) => (lt_of_lt_of_le hx h : _)

/-- Every ball has finite volume (the limit of the ratio is finite). -/
theorem ballVolume_ne_top (g : SmoothMetric n) (hA : PositiveSubunitAVR g) (R : ℝ) :
    ballVolume g R ≠ ⊤ := by
  obtain ⟨a, _, _, hT⟩ := hA
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hT.eventually (gt_mem_nhds ENNReal.ofReal_lt_top))
  set R' := max (max R R₀) 1
  have h1 : (1 : ℝ) ≤ R' := le_max_right _ _
  have hd0 : omega n * ENNReal.ofReal (R' ^ n) ≠ 0 :=
    mul_ne_zero omega_ne_zero (ENNReal.ofReal_pos.2 (pow_pos (by linarith) n)).ne'
  have hdt : omega n * ENNReal.ofReal (R' ^ n) ≠ ⊤ :=
    ENNReal.mul_ne_top omega_ne_top ENNReal.ofReal_ne_top
  have hlt := hR₀ R' (le_trans (le_max_right _ _) (le_max_left _ _))
  have : ballVolume g R' < ⊤ := by
    have e : ballVolume g R' / (omega n * ENNReal.ofReal (R' ^ n)) *
        (omega n * ENNReal.ofReal (R' ^ n)) = ballVolume g R' := ENNReal.div_mul_cancel hd0 hdt
    rw [← e]
    exact ENNReal.mul_lt_top hlt (lt_top_iff_ne_top.2 hdt)
  exact (lt_of_le_of_lt (ballVolume_mono g (le_trans (le_max_left _ _) (le_max_left _ _)))
    this).ne

/-- The real-valued form of the volume ratio converges to the same `a`. -/
theorem tendsto_ratio_toReal (g : SmoothMetric n) {a : ℝ} (ha : 0 ≤ a)
    (hT : Tendsto (fun R : ℝ => ballVolume g R / (omega n * ENNReal.ofReal (R ^ n)))
      atTop (𝓝 (ENNReal.ofReal a))) :
    Tendsto (fun R : ℝ => (ballVolume g R).toReal / ((omega n).toReal * R ^ n)) atTop (𝓝 a) := by
  have h := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hT
  rw [ENNReal.toReal_ofReal ha] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  simp only [Function.comp, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hR n)]



/-- The frozen Ricci tensor in the index layout of readers A and C. -/
theorem ricci_eq_A (g : SmoothMetric n) (x : Space n) (i j : Fin n) :
    ricci g x i j =
      (∑ k, (coordDeriv k (fun y => christoffel g y k i j) x -
        coordDeriv j (fun y => christoffel g y k i k) x)) +
      ∑ k, ∑ l, (christoffel g x k k l * christoffel g x l i j -
        christoffel g x k j l * christoffel g x l i k) := by
  unfold ricci
  congr 1
  simp only [Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [christoffel_symm g x k l k]; ring
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring

theorem quad_eq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    dotProduct v (M.mulVec v) = ∑ i, ∑ j, M i j * v i * v j := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The `n = 16`, `k = 50000` instance of the frozen claim (the frozen claim is existential in
`n`, `k`; the scope document says the construction uses these values). -/
def MainClaimAt (n k : ℕ) : Prop :=
  ∃ g : SmoothMetric n, Complete g ∧ RicciNonnegative g ∧ EuclideanNearOrigin g ∧
    PositiveSubunitAVR g ∧
    ∃ u : Fin (euclideanDimension n k + 1) → (Space n → ℝ),
      LinearIndependent ℝ u ∧ ∀ i, HarmonicGrowth g k (u i)

theorem mainClaim_iff : MainClaim ↔ ∃ n k, Even n ∧ 8 ≤ n ∧ 2 ≤ k ∧ MainClaimAt n k := by
  constructor
  · rintro ⟨n, k, g, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨n, k, h1, h2, h3, g, h4, h5, h6, h7, h8⟩
  · rintro ⟨n, k, h1, h2, h3, g, h4, h5, h6, h7, h8⟩
    exact ⟨n, k, g, h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem mainClaimAt_exists : ∃ n k, Even n ∧ 8 ≤ n ∧ 2 ≤ k ∧ MainClaimAt n k :=
  mainClaim_iff.1 main

/-! ## Reader C (same carrier `Fin n → ℝ`, same `fderiv` partials) -/

def toC (g : SmoothMetric n) : ReaderC.MetricData n where
  g := g.coeff
  smooth := g.smooth
  symm := fun x => by ext i j; exact coeff_symm g x j i
  posDef := g.positive

theorem C_ricci (g : SmoothMetric n) (x : Space n) (i j : Fin n) :
    ReaderC.ricci (toC g) i j x = ricci g x i j := by
  rw [ricci_eq_A]
  show (∑ k, coordDeriv k (fun y => christoffel g y k i j) x)
    - (∑ k, coordDeriv j (fun y => christoffel g y k i k) x)
    + (∑ k, ∑ l, christoffel g x k k l * christoffel g x l i j)
    - (∑ k, ∑ l, christoffel g x k j l * christoffel g x l i k) = _
  simp only [Finset.sum_sub_distrib]
  ring

theorem C_ricciNonneg (g : SmoothMetric n) (h : RicciNonnegative g) :
    ReaderC.RicciNonneg (toC g) := fun x v =>
  (h x v).trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [C_ricci]; ring)

theorem C_curveLength (g : SmoothMetric n) (γ : ℝ → Space n) :
    ReaderC.curveLength (toC g) γ = pathLength g γ := by
  unfold ReaderC.curveLength ReaderC.speed pathLength
  congr 1; funext t; congr 1
  exact quad_eq _ _

theorem C_dist (g : SmoothMetric n) (x y : Space n) :
    ReaderC.dG (toC g) x y = distance g x y := by
  unfold ReaderC.dG distance
  congr 1
  ext L
  simp only [Set.mem_image, ReaderC.curveSet, Set.mem_setOf_eq, C_curveLength]
  constructor
  · rintro ⟨γ, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨γ, h1, h2, h3, rfl⟩
  · rintro ⟨γ, h1, h2, h3, rfl⟩; exact ⟨γ, ⟨h1, h2, h3⟩, rfl⟩

theorem C_complete (g : SmoothMetric n) (h : Complete g) : ReaderC.IsCompleteRiem (toC g) := by
  unfold ReaderC.IsCompleteRiem
  simp only [C_dist]
  exact h

theorem C_ballVol (g : SmoothMetric n) (R : ℝ) : ReaderC.ballVol (toC g) R = ballVolume g R := by
  unfold ReaderC.ballVol ballVolume
  simp only [C_dist]
  rfl

theorem C_omegaN : ReaderC.omegaN n = (omega n).toReal := by
  unfold ReaderC.omegaN; rw [omega_eq]

theorem C_avr (g : SmoothMetric n) (h : PositiveSubunitAVR g) : ReaderC.AVRBetween (toC g) := by
  refine ⟨fun R _ => by rw [C_ballVol]; exact ballVolume_ne_top g h R, ?_⟩
  obtain ⟨a, ha0, ha1, hT⟩ := h
  refine ⟨a, ?_, ha0, ha1⟩
  simp only [C_ballVol, C_omegaN]
  exact tendsto_ratio_toReal g ha0.le hT

theorem C_harm (hDiv : DivergenceFormBridge) (g : SmoothMetric n) {k : ℕ} {u : Space n → ℝ}
    (h : HarmonicGrowth g k u) : u ∈ ReaderC.harmSpace (toC g) k := by
  obtain ⟨hu, hL, C, _, hC⟩ := h
  refine ⟨hu, fun x => (hDiv n g u hu x).trans (hL x), C, fun x => ?_⟩
  rw [C_dist]; exact hC x

/-- Stated for general `n`, `k` so that the kernel never evaluates `Nat.choose` at literals
(`eucCount 16 50000` and `euclideanDimension 16 50000` are only syntactically equal here). -/
theorem C_dimGT (hDiv : DivergenceFormBridge) {n k : ℕ} (g : SmoothMetric n)
    {u : Fin (euclideanDimension n k + 1) → (Space n → ℝ)} (hu : LinearIndependent ℝ u)
    (hH : ∀ i, HarmonicGrowth g k (u i)) :
    ReaderC.DimGreaterThan (ReaderC.harmSpace (toC g) k) (ReaderC.eucCount n k) :=
  ⟨u, fun i => C_harm hDiv g (hH i), hu⟩

/-- Reader C's thm:main, modulo the divergence-form bridge. -/
theorem closure_C_reader_main (hDiv : DivergenceFormBridge) : type_of% @ReaderC.reader_main := by
  obtain ⟨n, k, g, hn, h8, hk, hC, hR, hE, hA, u, hu, hH⟩ := main
  exact ⟨n, k, toC g, hn, h8, hk, C_complete g hC, C_ricciNonneg g hR, hE, C_avr g hA,
    u, fun i => C_harm hDiv g (hH i), hu⟩

/-- Reader C's abstract sentence (a sub-conjunction of thm:main), modulo the same bridge. -/
theorem closure_C_reader_abstract (hDiv : DivergenceFormBridge) :
    type_of% @ReaderC.reader_abstract := by
  obtain ⟨n, k, G, hn, h8, hk, hC, hR, _, _, hD⟩ := closure_C_reader_main hDiv
  exact ⟨n, k, G, hn, h8, hk, hC, hR, hD⟩

/-- Reader C's `n = 16`, `k = 50000` sentence, modulo the bridge and the `16, 50000` instance
of the frozen claim (no frozen statement fixes `n` and `k`). -/
theorem closure_C_reader_n16_k50000 (hDiv : DivergenceFormBridge)
    (h16 : MainClaimAt 16 50000) : type_of% @ReaderC.reader_n16_k50000 := by
  obtain ⟨g, hC, hR, hE, hA, u, hu, hH⟩ := h16
  exact ⟨toC g, C_complete g hC, C_ricciNonneg g hR, hE, C_avr g hA, C_dimGT hDiv g hu hH⟩

/-! ## Readers A and B: transport from `EuclideanSpace ℝ (Fin n)` to `Fin n → ℝ` -/

/-- The coordinate identification `EuclideanSpace ℝ (Fin n) ≃L Fin n → ℝ`. -/
noncomputable abbrev Lq (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃L[ℝ] Space n :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)

theorem Lq_apply (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) : Lq n v i = v i := rfl

theorem diff_of_C1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {γ : ℝ → F}
    (h : ContDiff ℝ 1 γ) : Differentiable ℝ γ := by
  first
  | exact h.differentiable one_ne_zero
  | exact h.differentiable le_rfl

theorem deriv_Lq {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : Differentiable ℝ γ) (t : ℝ) :
    deriv (Lq n ∘ γ) t = Lq n (deriv γ t) :=
  ((Lq n).hasFDerivAt.comp_hasDerivAt t (hγ t).hasDerivAt).deriv

theorem deriv_Lq_symm {γ : ℝ → Space n} (hγ : Differentiable ℝ γ) (t : ℝ) :
    deriv ((Lq n).symm ∘ γ) t = (Lq n).symm (deriv γ t) :=
  ((Lq n).symm.hasFDerivAt.comp_hasDerivAt t (hγ t).hasDerivAt).deriv

/-- Curve sets on the two carriers have the same lengths. -/
theorem curve_set_transport (Φ : (ℝ → EuclideanSpace ℝ (Fin n)) → ℝ)
    (Ψ : (ℝ → Space n) → ℝ) (h : ∀ γ, ContDiff ℝ 1 γ → Φ γ = Ψ (Lq n ∘ γ))
    (x y : EuclideanSpace ℝ (Fin n)) :
    {L : ℝ | ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧ Φ γ = L}
      = {L : ℝ | ∃ γ : ℝ → Space n, ContDiff ℝ 1 γ ∧ γ 0 = Lq n x ∧ γ 1 = Lq n y ∧
          L = Ψ γ} := by
  ext L
  constructor
  · rintro ⟨γ, h1, h2, h3, rfl⟩
    exact ⟨Lq n ∘ γ, (Lq n).contDiff.comp h1, by simp [h2], by simp [h3], h γ h1⟩
  · rintro ⟨γ, h1, h2, h3, rfl⟩
    refine ⟨(Lq n).symm ∘ γ, (Lq n).symm.contDiff.comp h1, by simp [h2], by simp [h3], ?_⟩
    rw [h _ ((Lq n).symm.contDiff.comp h1)]
    first
    | (congr 1; done)
    | (congr 1; funext t; simp)

/-! ### Reader A -/

noncomputable def toA (g : SmoothMetric n) : ReaderA.MetricField n := fun x => g.coeff (Lq n x)

theorem A_pd (f : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n) :
    ReaderA.pd i f = fun x => coordDeriv i (f ∘ (Lq n).symm) (Lq n x) := by
  funext x
  have hf : f = (f ∘ (Lq n).symm) ∘ Lq n := by funext y; simp
  unfold ReaderA.pd coordDeriv
  conv_lhs => rw [hf, (Lq n).comp_right_fderiv]
  simp only [ContinuousLinearMap.coe_comp', ContinuousLinearEquiv.coe_coe, Function.comp_apply]
  all_goals (first
    | (congr 1; done)
    | (congr 1; ext j; simp [EuclideanSpace.single_apply, Pi.single_apply]))

theorem A_christoffel (g : SmoothMetric n) (k i j : Fin n) :
    ReaderA.christoffel (toA g) k i j = fun x => christoffel g (Lq n x) k i j := by
  funext x
  simp only [ReaderA.christoffel, ReaderA.ginv, toA, A_pd, Function.comp_def,
    ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem A_ricci (g : SmoothMetric n) (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ReaderA.ricci (toA g) i j x = ricci g (Lq n x) i j := by
  rw [ricci_eq_A]
  simp only [ReaderA.ricci, A_christoffel, A_pd, Function.comp_def,
    ContinuousLinearEquiv.apply_symm_apply]

theorem A_laplace (g : SmoothMetric n) (U : Space n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ReaderA.laplaceBeltrami (toA g) (fun y => U (Lq n y)) x = laplaceBeltrami g U (Lq n x) := by
  simp only [ReaderA.laplaceBeltrami, laplaceBeltrami, ReaderA.ginv, toA, A_christoffel, A_pd,
    Function.comp_def, ContinuousLinearEquiv.apply_symm_apply]

theorem A_curveLength (g : SmoothMetric n) (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : ContDiff ℝ 1 γ) : ReaderA.curveLength (toA g) γ = pathLength g (Lq n ∘ γ) := by
  unfold ReaderA.curveLength pathLength
  congr 1; funext t
  rw [deriv_Lq (diff_of_C1 hγ)]
  rfl

theorem A_dist (g : SmoothMetric n) (x y : EuclideanSpace ℝ (Fin n)) :
    ReaderA.riemDist (toA g) x y = distance g (Lq n x) (Lq n y) := by
  unfold ReaderA.riemDist distance
  rw [curve_set_transport _ _ (A_curveLength g)]

theorem A_ballVolume (g : SmoothMetric n) (R : ℝ) :
    ReaderA.ballVolume (toA g) R = ballVolume g R := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.measurableEmbedding _)
    (fun z => ENNReal.ofReal (Real.sqrt (g.coeff z).det)) {z | distance g 0 z < R}
  unfold ReaderA.ballVolume ballVolume
  simp only [A_dist, map_zero]
  exact h

theorem A_omega : ReaderA.omega n = omega n := omega_eq.symm

theorem complete_tendsto (g : SmoothMetric n) (h : Complete g) (z : ℕ → Space n)
    (hz : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, distance g (z p) (z q) < ε) :
    ∃ x, Tendsto (fun p => distance g (z p) x) atTop (𝓝 0) := by
  obtain ⟨x, hx⟩ := h z hz
  refine ⟨x, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hx ε hε
  refine ⟨N, fun p hp => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (distance_nonneg g _ _)]
  exact hN p hp

theorem A_complete (g : SmoothMetric n) (h : Complete g) : ReaderA.IsCompleteMetric (toA g) := by
  intro z hz
  simp only [A_dist] at hz
  obtain ⟨x, hx⟩ := complete_tendsto g h (fun p => Lq n (z p)) hz
  refine ⟨(Lq n).symm x, ?_⟩
  simpa only [A_dist, ContinuousLinearEquiv.apply_symm_apply] using hx

theorem A_ricciNonneg (g : SmoothMetric n) (h : RicciNonnegative g) :
    ReaderA.RicciNonneg (toA g) := fun x v => by
  simpa only [A_ricci] using h (Lq n x) v

theorem A_smooth (g : SmoothMetric n) : ReaderA.IsSmoothMetric (toA g) :=
  ⟨fun i j => (g.smooth i j).comp (Lq n).contDiff, fun x => g.positive _⟩

theorem norm_sq_Eucl (x : EuclideanSpace ℝ (Fin n)) : ‖x‖ ^ 2 = ∑ i, (Lq n x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Lq_apply, Real.norm_eq_abs, sq_abs]

theorem A_euclNear (g : SmoothMetric n) (h : EuclideanNearOrigin g) :
    ReaderA.EuclideanNearOrigin (toA g) := by
  obtain ⟨ε, hε, hg⟩ := h
  refine ⟨ε, hε, fun x hx => hg (Lq n x) ?_⟩
  rw [← norm_sq_Eucl]
  exact pow_lt_pow_left₀ hx (norm_nonneg _) two_ne_zero

theorem A_avr (g : SmoothMetric n) (h : PositiveSubunitAVR g) :
    ReaderA.AVRStrictlyBetweenZeroOne (toA g) := by
  obtain ⟨a, ha0, ha1, hT⟩ := h
  refine ⟨ENNReal.ofReal a, ENNReal.ofReal_pos.2 ha0, ENNReal.ofReal_lt_one.2 ha1, ?_⟩
  have e : ReaderA.volumeRatio (toA g) =
      fun R : ℝ => ballVolume g R / (omega n * ENNReal.ofReal (R ^ n)) := by
    funext R; simp only [ReaderA.volumeRatio, A_ballVolume, A_omega]
  rw [e]; exact hT

theorem C2_of_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (h : ContDiff ℝ ∞ f) : ContDiff ℝ 2 f := by
  first
  | (refine h.of_le ?_; exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤))
  | (refine h.of_le ?_; exact WithTop.coe_le_coe.2 le_top)
  | (exact_mod_cast contDiff_infty.1 h 2)

theorem A_harm (g : SmoothMetric n) {k : ℕ} {U : Space n → ℝ} (h : HarmonicGrowth g k U) :
    (fun y => U (Lq n y)) ∈ ReaderA.harmonicGrowth (toA g) k := by
  obtain ⟨hu, hL, C, _, hC⟩ := h
  refine ⟨⟨C2_of_smooth (hu.comp (Lq n).contDiff), fun x => ?_⟩, C, fun x => ?_⟩
  · rw [A_laplace]; exact hL _
  · rw [A_dist, map_zero]; exact hC _

/-- Composition with `Lq` preserves linear independence of a family of functions. -/
theorem linIndep_comp {N : ℕ} {u : Fin N → (Space n → ℝ)} (hu : LinearIndependent ℝ u) :
    LinearIndependent ℝ (fun i (y : EuclideanSpace ℝ (Fin n)) => u i (Lq n y)) :=
  hu.map' (LinearMap.funLeft ℝ ℝ (Lq n))
    (LinearMap.ker_eq_bot.2 (LinearMap.funLeft_injective_of_surjective _ _ _ (Lq n).surjective))

/-- `N` linearly independent elements of `S` give `Module.rank (span S) ≥ N`. -/
theorem card_le_rank_span {M : Type} [AddCommGroup M] [Module ℝ M] {S : Set M} {N : ℕ}
    {v : Fin N → M} (hv : LinearIndependent ℝ v) (hS : ∀ i, v i ∈ S) :
    (N : Cardinal) ≤ Module.rank ℝ (Submodule.span ℝ S) := by
  have h1 := rank_span hv
  rw [Cardinal.mk_range_eq v hv.injective, Cardinal.mk_fin] at h1
  rw [← h1]
  exact Submodule.rank_mono (Submodule.span_mono (Set.range_subset_iff.2 hS))

/-- Missing bridge (c) for reader A's thm:main: the Euclidean space `ℋ_k(ℝⁿ, g_E)` (reader A's
`hdim (gEucl n) k`) has rank at most the printed count. This is the `≤` half of reader A's own
`reading_euclidean_comparator` (a classical theorem: harmonic functions of polynomial growth
`≤ k` on `ℝⁿ` are harmonic polynomials of degree `≤ k`); no frozen statement covers it. -/
def EuclideanRankBoundA : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    ReaderA.hdim (ReaderA.gEucl n) k ≤ (euclideanDimension n k : Cardinal)

theorem euclideanRankBoundA_of_reading (h : type_of% @ReaderA.reading_euclidean_comparator) :
    EuclideanRankBoundA := fun n k hn hk => (h n k hn hk).le

/-- Missing bridge (c) for reader A's abstract readings: the real harmonic polynomials of degree
`≤ k` span a space of rank at most the printed count (Laplacian `P_k → P_{k-2}` surjective). -/
def HarmonicPolyRankBound : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    ReaderA.harmonicPolyDim n k ≤ (euclideanDimension n k : Cardinal)

theorem A_hdim_gt {n k : ℕ} (g : SmoothMetric n) {u : Fin (euclideanDimension n k + 1) → (Space n → ℝ)}
    (hu : LinearIndependent ℝ u) (hH : ∀ i, HarmonicGrowth g k (u i)) :
    (euclideanDimension n k : Cardinal) < ReaderA.hdim (toA g) k := by
  have := card_le_rank_span (linIndep_comp hu) fun i => A_harm g (hH i)
  refine lt_of_lt_of_le ?_ this
  exact_mod_cast Nat.lt_succ_self _

theorem closure_A_reading_thm_main (hE : EuclideanRankBoundA) :
    type_of% @ReaderA.reading_thm_main := by
  obtain ⟨n, k, g, hn, h8, hk, hC, hR, hEu, hA, u, hu, hH⟩ := main
  exact ⟨n, k, hn, h8, hk, toA g, A_smooth g, A_complete g hC, A_ricciNonneg g hR,
    lt_of_le_of_lt (hE n k (by omega) (by omega)) (A_hdim_gt g hu hH), A_euclNear g hEu,
    A_avr g hA⟩

theorem closure_A_reading_choices_16_50000 (hE : EuclideanRankBoundA)
    (h16 : MainClaimAt 16 50000) : type_of% @ReaderA.reading_choices_16_50000 := by
  obtain ⟨g, hC, hR, hEu, hA, u, hu, hH⟩ := h16
  exact ⟨toA g, A_smooth g, A_complete g hC, A_ricciNonneg g hR,
    lt_of_le_of_lt (hE 16 50000 (by norm_num) (by norm_num)) (A_hdim_gt g hu hH),
    A_euclNear g hEu, A_avr g hA⟩

theorem closure_A_reading_abstract_sentences12_without_tangent_cones
    (hP : HarmonicPolyRankBound) :
    type_of% @ReaderA.reading_abstract_sentences12_without_tangent_cones := by
  obtain ⟨n, k, g, hn, h8, hk, hC, hR, hEu, hA, u, hu, hH⟩ := main
  exact ⟨n, k, hn, h8, hk, toA g, A_complete g hC, A_smooth g, A_ricciNonneg g hR,
    lt_of_le_of_lt (hP n k (by omega) (by omega)) (A_hdim_gt g hu hH), A_euclNear g hEu,
    A_avr g hA⟩

theorem closure_A_reading_abstract_sentence1 (hP : HarmonicPolyRankBound) :
    type_of% @ReaderA.reading_abstract_sentence1 := by
  obtain ⟨n, k, hn, h8, hk, g, h1, h2, h3, h4, _⟩ :=
    closure_A_reading_abstract_sentences12_without_tangent_cones hP
  exact ⟨n, k, hn, h8, hk, g, h1, h2, h3, h4⟩

/-! ### Reader B (partials by `deriv` along coordinate lines, divergence-form Laplacian) -/

theorem diff_of_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (h : ContDiff ℝ ∞ f) : Differentiable ℝ f :=
  (contDiff_infty_iff_fderiv.1 h).1

/-- Reader B's line-derivative partial equals the frozen `coordDeriv` on differentiable maps. -/
theorem B_pd (F : Space n → ℝ) (hF : Differentiable ℝ F) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ y, f y = F (Lq n y)) (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ReaderB.pd k f x = coordDeriv k F (Lq n x) := by
  have hline : (fun t : ℝ => f (x + t • EuclideanSpace.single k (1 : ℝ))) =
      fun t => F (Lq n x + t • (Pi.single k 1 : Space n)) := by
    funext t; rw [hf]
    all_goals (first
    | (congr 1; done)
    | (congr 1; ext j; simp [EuclideanSpace.single_apply, Pi.single_apply]))
  have hd : HasDerivAt (fun t : ℝ => Lq n x + t • (Pi.single k 1 : Space n))
      (Pi.single k 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k 1 : Space n)).const_add (Lq n x)
  unfold ReaderB.pd coordDeriv
  rw [hline]
  exact ((hF _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)).deriv

noncomputable def toB (g : SmoothMetric n) : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
  fun x => g.coeff (Lq n x)

theorem B_Gam (g : SmoothMetric n) (y : EuclideanSpace ℝ (Fin n)) (a b c : Fin n) :
    ReaderB.Gam (toB g) y a b c = christoffel g (Lq n y) a b c := by
  unfold ReaderB.Gam christoffel
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [B_pd (fun z => g.coeff z c l) (diff_of_smooth (g.smooth c l))
      (f := fun y => toB g y c l) (fun _ => rfl),
    B_pd (fun z => g.coeff z b l) (diff_of_smooth (g.smooth b l))
      (f := fun y => toB g y b l) (fun _ => rfl),
    B_pd (fun z => g.coeff z b c) (diff_of_smooth (g.smooth b c))
      (f := fun y => toB g y b c) (fun _ => rfl)]
  rfl

theorem B_Ric (g : SmoothMetric n) (x : EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    ReaderB.Ric (toB g) x j k = ricci g (Lq n x) j k := by
  rw [ricci_eq_A, ← Finset.sum_add_distrib]
  unfold ReaderB.Ric
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [B_pd (fun z => christoffel g z i j k) (diff_of_smooth (contDiff_christoffel g i j k))
      (f := fun y => ReaderB.Gam (toB g) y i j k) (fun y => B_Gam g y i j k),
    B_pd (fun z => christoffel g z i i j) (diff_of_smooth (contDiff_christoffel g i i j))
      (f := fun y => ReaderB.Gam (toB g) y i i j) (fun y => B_Gam g y i i j)]
  simp only [B_Gam]
  have hs : (fun z => christoffel g z i i j) = fun z => christoffel g z i j i :=
    funext fun z => christoffel_symm g z i i j
  rw [hs]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [christoffel_symm g (Lq n x) p i j]

theorem B_lap (g : SmoothMetric n) {U : Space n → ℝ} (hU : ContDiff ℝ ∞ U)
    (x : EuclideanSpace ℝ (Fin n)) :
    ReaderB.lap (toB g) (fun y => U (Lq n y)) x =
      (1 / Real.sqrt (g.coeff (Lq n x)).det) *
        ∑ i, coordDeriv i (fun y => Real.sqrt (g.coeff y).det *
          ∑ j, (g.coeff y)⁻¹ i j * coordDeriv j U y) (Lq n x) := by
  have h1 : ∀ j y, ReaderB.pd j (fun y => U (Lq n y)) y = coordDeriv j U (Lq n y) :=
    fun j y => B_pd U (diff_of_smooth hU) (fun _ => rfl) j y
  unfold ReaderB.lap
  simp only [h1]
  rw [one_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact B_pd _ (diff_of_smooth (contDiff_flux g hU i)) (fun _ => rfl) i x

theorem B_curveLength (g : SmoothMetric n) (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : ContDiff ℝ 1 γ) : ReaderB.curveLength (toB g) γ = pathLength g (Lq n ∘ γ) := by
  unfold ReaderB.curveLength pathLength
  congr 1; funext t
  rw [deriv_Lq (diff_of_C1 hγ)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, Lq_apply, toB]
  ring

theorem B_dist (g : SmoothMetric n) (x y : EuclideanSpace ℝ (Fin n)) :
    ReaderB.dg (toB g) x y = distance g (Lq n x) (Lq n y) := by
  unfold ReaderB.dg distance
  rw [curve_set_transport _ _ (B_curveLength g)]

theorem B_volBall (g : SmoothMetric n) (R : ℝ) : ReaderB.volBall (toB g) R = ballVolume g R := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.measurableEmbedding _)
    (fun z => ENNReal.ofReal (Real.sqrt (g.coeff z).det)) {z | distance g 0 z < R}
  unfold ReaderB.volBall ballVolume
  simp only [B_dist, map_zero]
  exact h

theorem B_omega : ReaderB.omega n = omega n := omega_eq.symm

theorem B_complete (g : SmoothMetric n) (h : Complete g) : ReaderB.DgComplete (toB g) := by
  intro z hz
  simp only [B_dist] at hz
  obtain ⟨x, hx⟩ := complete_tendsto g h (fun p => Lq n (z p)) hz
  refine ⟨(Lq n).symm x, ?_⟩
  simpa only [B_dist, ContinuousLinearEquiv.apply_symm_apply] using hx

theorem B_isMetric (g : SmoothMetric n) : ReaderB.IsMetric n (toB g) where
  smooth := fun i j => (g.smooth i j).comp (Lq n).contDiff
  symm := fun x => by ext i j; exact coeff_symm g _ j i
  posdef := fun x v hv => by
    have h := (g.positive (Lq n x)).dotProduct_mulVec_pos hv
    simpa [toB] using h

theorem B_ricNonneg (g : SmoothMetric n) (h : RicciNonnegative g) :
    ReaderB.RicNonneg (toB g) := fun x v => by
  simpa only [B_Ric] using h (Lq n x) v

theorem B_harm (hDiv : DivergenceFormBridge) (g : SmoothMetric n) {k : ℕ} {U : Space n → ℝ}
    (h : HarmonicGrowth g k U) : (fun y => U (Lq n y)) ∈ ReaderB.Hk (toB g) k := by
  obtain ⟨hu, hL, C, _, hC⟩ := h
  refine ⟨⟨C2_of_smooth (hu.comp (Lq n).contDiff), fun x => ?_⟩, C, fun x => ?_⟩
  · rw [B_lap g hu, hDiv n g U hu]; exact hL _
  · rw [B_dist, map_zero]; exact hC _

theorem B_mainProps (hDiv : DivergenceFormBridge) {n k : ℕ} (g : SmoothMetric n)
    (hC : Complete g) (hR : RicciNonnegative g) (hEu : EuclideanNearOrigin g)
    (hA : PositiveSubunitAVR g) {u : Fin (euclideanDimension n k + 1) → (Space n → ℝ)}
    (hu : LinearIndependent ℝ u) (hH : ∀ i, HarmonicGrowth g k (u i)) :
    ReaderB.MainProps n k (toB g) := by
  refine ⟨B_isMetric g, B_complete g hC, B_ricNonneg g hR,
    ⟨fun i y => u i (Lq n y), linIndep_comp hu, fun i => B_harm hDiv g (hH i)⟩, ?_, ?_⟩
  · obtain ⟨ε, hε, hg⟩ := hEu
    refine ⟨ε, hε, fun x hx => hg (Lq n x) ?_⟩
    rw [← norm_sq_Eucl]
    exact pow_lt_pow_left₀ hx (norm_nonneg _) two_ne_zero
  · obtain ⟨a, ha0, ha1, hT⟩ := hA
    refine ⟨ENNReal.ofReal a, ENNReal.ofReal_pos.2 ha0, ENNReal.ofReal_lt_one.2 ha1,
      hT.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 0] with R hR
    rw [B_volBall, B_omega, ENNReal.ofReal_pow hR]
    congr 1
    exact mul_comm _ _

theorem closure_B_readingMain (hDiv : DivergenceFormBridge) : type_of% @ReaderB.readingMain := by
  obtain ⟨n, k, g, hn, h8, hk, hC, hR, hEu, hA, u, hu, hH⟩ := main
  exact ⟨n, k, hn, h8, hk, toB g, B_mainProps hDiv g hC hR hEu hA hu hH⟩

theorem closure_B_readingAbstract (hDiv : DivergenceFormBridge) :
    type_of% @ReaderB.readingAbstract := by
  obtain ⟨n, k, hn, h8, hk, g, hM⟩ := closure_B_readingMain hDiv
  exact ⟨n, k, hn, h8, hk, g, hM⟩

theorem closure_B_reading_n16_k50000 (hDiv : DivergenceFormBridge)
    (h16 : MainClaimAt 16 50000) : type_of% @ReaderB.reading_n16_k50000 := by
  obtain ⟨g, hC, hR, hEu, hA, u, hu, hH⟩ := h16
  exact ⟨toB g, B_mainProps hDiv g hC hR hEu hA hu hH⟩

end HarmonicdimClosure

#print axioms HarmonicdimClosure.closure_C_reader_main
#print axioms HarmonicdimClosure.closure_C_reader_abstract
#print axioms HarmonicdimClosure.closure_C_reader_n16_k50000
#print axioms HarmonicdimClosure.closure_A_reading_thm_main
#print axioms HarmonicdimClosure.closure_A_reading_choices_16_50000
#print axioms HarmonicdimClosure.closure_A_reading_abstract_sentences12_without_tangent_cones
#print axioms HarmonicdimClosure.closure_A_reading_abstract_sentence1
#print axioms HarmonicdimClosure.closure_B_readingMain
#print axioms HarmonicdimClosure.closure_B_readingAbstract
#print axioms HarmonicdimClosure.closure_B_reading_n16_k50000
#print axioms HarmonicdimClosure.distance_isGLB
#print axioms HarmonicdimClosure.pathLength_intervalIntegrable
#print axioms HarmonicdimClosure.euclideanDimension_succ_succ
#print axioms HarmonicdimClosure.euclideanDimension_add_choose
#print axioms HarmonicdimClosure.euclideanDimension_two
#print axioms HarmonicdimClosure.mainClaim_iff
#print axioms HarmonicdimClosure.euclideanRankBoundA_of_reading
#print axioms HarmonicdimClosure.christoffel_symm
#print axioms HarmonicdimClosure.ricci_eq_A
#print axioms HarmonicdimClosure.contDiff_christoffel
#print axioms HarmonicdimClosure.omega_eq
#print axioms HarmonicdimClosure.ballVolume_ne_top
