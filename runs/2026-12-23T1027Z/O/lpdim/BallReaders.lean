import Readings.lpdim
import Closure.LpDimBall

/-!
# O70: Ball's theorem in readers A's and C's terms; reader C's existence theorem closed outright

Run 2026-12-23T1027Z (auditor under 48.4). From `BallLp.ball_isometric` (Mathlib only):

* `readerA_admissible`: reader A's `Admissible p n D (n * n + 1)` for every `p > 1`, `n ≥ 2`, `D ≥ 1`
  (scale `s = 1`, the embedding is isometric);
* `readerC_hasEmbeddingDim`: reader C's `HasEmbeddingDim p D n (n * n + 1)` likewise;
* `closure_C_exists : type_of% @ReaderC.reading_lpdim_exists`: reader C's existence of the least `d`
  (`d_p(n, D)` exists for every `p > 1`, `D ≥ 1`, `n ≥ 2`; `p = 2` included), with no frozen statement.

The frozen statement gave this only for `D > 1` or `n ≥ 9` (`Closure.LpDim.closure_C_exists_partial`).
-/

open MeasureTheory

namespace TargetO.LpDimBall

/-- Reader A's admissibility of `n * n + 1` at every distortion `D ≥ 1`. -/
theorem readerA_admissible {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 2 ≤ n) {D : ℝ} (hD : 1 ≤ D) :
    ReaderA.Admissible p n D (n * n + 1) := by
  intro Ω _ μ x _
  obtain ⟨y, hy⟩ := BallLp.ball_isometric hp hn μ x
  have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  refine ⟨fun i => WithLp.toLp _ (y i), 1, one_pos, fun i j => ?_⟩
  have hnorm : ‖(WithLp.toLp (ENNReal.ofReal p) (y i) : ReaderA.Ellp p (n * n + 1)) - WithLp.toLp _ (y j)‖ =
      ‖x i - x j‖ := by
    rw [PiLp.norm_eq_sum (by rw [hpt]; linarith), hpt]
    simp only [PiLp.sub_apply, PiLp.toLp_apply, Real.norm_eq_abs]
    have hnn : 0 ≤ ‖x i - x j‖ := by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg
    rw [hy i j, one_div]
    exact Real.rpow_rpow_inv (x := ‖x i - x j‖) hnn (by linarith)
  rw [hnorm]
  have hnn : 0 ≤ ‖x i - x j‖ := by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg
  constructor
  · rw [one_mul]
  · nlinarith

/-- Reader C's `L_p` distance of two `MemLp` representatives is the `Lp` norm of their difference. -/
theorem lpDist_eq (p : ℝ) (hp : 1 < p) {α : Type} [MeasurableSpace α] (μ : Measure α) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ) :
    ReaderC.lpDist p μ f g = ‖hf.toLp f - hg.toLp g‖ := by
  have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hp0 : ENNReal.ofReal p ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  rw [← MemLp.toLp_sub, Lp.norm_toLp, MemLp.eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top (hf.sub hg),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _), hpt]
  simp [ReaderC.lpDist, ReaderC.lpNorm, Real.norm_eq_abs, one_div]

/-- Reader C's embedding property for `n * n + 1` coordinates at every distortion `D ≥ 1`. -/
theorem readerC_hasEmbeddingDim {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 2 ≤ n) {D : ℝ} (hD : 1 ≤ D) :
    ReaderC.HasEmbeddingDim p D n (n * n + 1) := by
  intro α _ μ x hx _
  let X : Fin n → Lp ℝ (ENNReal.ofReal p) μ := fun i => (hx i).toLp (x i)
  obtain ⟨y, hy⟩ := BallLp.ball_isometric hp hn μ X
  have hd : ∀ i j, ReaderC.lpDist p μ (x i) (x j) = ‖X i - X j‖ := fun i j => lpDist_eq p hp μ (hx i) (hx j)
  have hfin : ∀ i j, ReaderC.lpFinDist p (y i) (y j) = ‖X i - X j‖ := fun i j => by
    simp only [ReaderC.lpFinDist, ReaderC.lpFinNorm]
    have hnn : 0 ≤ ‖X i - X j‖ := by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg
    rw [hy i j, one_div]
    exact Real.rpow_rpow_inv (x := ‖X i - X j‖) hnn (by linarith)
  refine ⟨1, one_pos, y, fun i j => ?_⟩
  rw [hd, hfin]
  have hnn : 0 ≤ ‖X i - X j‖ := by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg
  constructor
  · rw [one_mul]
  · nlinarith

open Classical in
/-- **Reader C's existence theorem, closed outright** (no frozen statement): the least `d` exists. -/
theorem closure_C_exists : type_of% @ReaderC.reading_lpdim_exists := by
  intro p D hp hD n hn
  have h : ∃ d, ReaderC.HasEmbeddingDim p D n d := ⟨_, readerC_hasEmbeddingDim hp hn hD⟩
  exact ⟨Nat.find h, Nat.find_spec h, fun d' hd' => Nat.find_min' h hd'⟩

end TargetO.LpDimBall

#print axioms TargetO.LpDimBall.readerA_admissible
#print axioms TargetO.LpDimBall.readerC_hasEmbeddingDim
#print axioms TargetO.LpDimBall.closure_C_exists
