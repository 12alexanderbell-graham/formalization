import Closure.ConductivityDensity

/-!
# The ball `B(0,3)` is a Lipschitz domain in each reader's sense (O125, run 2026-12-03T0228Z)

`ConductivityClosure.BallLipschitzA/B/C` (run 2026-12-03T0028Z, stated as named missing facts).
Near a boundary point `p` (`‖p‖ = 3`), with the outward unit normal `ν = p/3` and
`perp z = z - ⟪z, ν⟫ ν`, a point `z` with `‖z - p‖ < 1` lies in the ball iff
`⟪z, ν⟫ < G ‖perp z‖`, where `G s = √(9 - m(s)²)` and `m(s) = max (min s 2) 0` (the truncation
makes `G` globally Lipschitz; on the neighbourhood `‖perp z‖ < 1` it is `√(9 - ‖perp z‖²)`).
-/

open MeasureTheory Filter Topology Submodule
open scoped RealInnerProductSpace

noncomputable section

namespace BallLipschitz

abbrev V := EuclideanSpace ℝ (Fin 3)

/-! ## The truncated profile -/

def m (s : ℝ) : ℝ := max (min s 2) 0

def G (s : ℝ) : ℝ := √(9 - m s ^ 2)

theorem m_nonneg (s : ℝ) : 0 ≤ m s := le_max_right _ _

theorem m_le_two (s : ℝ) : m s ≤ 2 := max_le (min_le_right _ _) (by norm_num)

theorem abs_m_sub (s t : ℝ) : |m s - m t| ≤ |s - t| := by
  unfold m
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  refine max_le ?_ (by simp)
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  exact max_le le_rfl (by simp)

theorem m_of_lt {s : ℝ} (h0 : 0 ≤ s) (h2 : s < 2) : m s = s := by
  unfold m
  rw [min_eq_left h2.le, max_eq_left h0]

theorem lipschitz_G : LipschitzWith 4 G := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  simp only [Real.dist_eq, NNReal.coe_ofNat]
  set x := m s
  set y := m t
  have hx0 := m_nonneg s
  have hx2 := m_le_two s
  have hy0 := m_nonneg t
  have hy2 := m_le_two t
  have hxy : |x - y| ≤ |s - t| := abs_m_sub s t
  set A := 9 - x ^ 2 with hA
  set B := 9 - y ^ 2 with hB
  have hA4 : 4 ≤ A := by nlinarith
  have hB4 : 4 ≤ B := by nlinarith
  have ha := Real.sq_sqrt (show 0 ≤ A by linarith)
  have hb := Real.sq_sqrt (show 0 ≤ B by linarith)
  have ha2 : 2 ≤ √A := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hA4
  have hb2 : 2 ≤ √B := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hB4
  have key : |√A - √B| * (√A + √B) = |A - B| := by
    rw [← abs_of_pos (show 0 < √A + √B by linarith), ← abs_mul]
    congr 1
    nlinarith [ha, hb]
  have hAB : |A - B| ≤ 4 * |x - y| := by
    have : A - B = (y - x) * (y + x) := by rw [hA, hB]; ring
    rw [this, abs_mul, abs_sub_comm, abs_of_nonneg (show 0 ≤ y + x by linarith)]
    nlinarith [abs_nonneg (x - y)]
  have h4 : |√A - √B| * 4 ≤ |√A - √B| * (√A + √B) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  show |√A - √B| ≤ 4 * |s - t|
  nlinarith [abs_nonneg (√A - √B), abs_nonneg (s - t)]

/-! ## Orthogonal decomposition along a unit vector -/

def perp (ν z : V) : V := z - ⟪z, ν⟫ • ν

theorem norm_sq_split {ν : V} (hν : ‖ν‖ = 1) (z : V) :
    ‖z‖ ^ 2 = ⟪z, ν⟫ ^ 2 + ‖perp ν z‖ ^ 2 := by
  unfold perp
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs, hν]
  ring

theorem norm_perp_le {ν : V} (hν : ‖ν‖ = 1) (z : V) : ‖perp ν z‖ ≤ ‖z‖ := by
  have h := norm_sq_split hν z
  have h1 := norm_nonneg (perp ν z)
  have h2 := norm_nonneg z
  nlinarith [sq_nonneg ⟪z, ν⟫]

theorem perp_sub (ν z w : V) : perp ν (z - w) = perp ν z - perp ν w := by
  unfold perp
  rw [inner_sub_left, sub_smul]
  abel

theorem perp_smul_self {ν : V} (hν : ‖ν‖ = 1) (c : ℝ) : perp ν (c • ν) = 0 := by
  unfold perp
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hν]
  simp

theorem perp_add_smul {ν : V} (hν : ‖ν‖ = 1) (z : V) (t : ℝ) : perp ν (z + t • ν) = perp ν z := by
  unfold perp
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν, add_smul]
  simp only [one_pow, mul_one]
  abel

theorem lipschitz_perp {ν : V} (hν : ‖ν‖ = 1) : LipschitzWith 1 (perp ν) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [dist_eq_norm, dist_eq_norm, ← perp_sub, NNReal.coe_one, one_mul]
  exact norm_perp_le hν _

/-! ## The core equivalence near a boundary point -/

theorem unit_of {p : V} (hp : ‖p‖ = 3) : ‖(1 / 3 : ℝ) • p‖ = 1 := by
  rw [norm_smul, hp]; norm_num

theorem core {p z : V} (hp : ‖p‖ = 3) (hz : ‖z - p‖ < 1) :
    ‖z‖ < 3 ↔ ⟪z, (1 / 3 : ℝ) • p⟫ < G ‖perp ((1 / 3 : ℝ) • p) z‖ := by
  set ν : V := (1 / 3 : ℝ) • p with hνdef
  have hν : ‖ν‖ = 1 := unit_of hp
  have hpν : p = (3 : ℝ) • ν := by rw [hνdef, smul_smul]; norm_num
  have hperp : perp ν z = perp ν (z - p) := by
    rw [perp_sub, hpν, perp_smul_self hν, sub_zero]
  have hb : ‖perp ν z‖ < 1 := by
    rw [hperp]; exact lt_of_le_of_lt (norm_perp_le hν _) hz
  have ha : 2 < ⟪z, ν⟫ := by
    have e : ⟪z, ν⟫ = 3 + ⟪z - p, ν⟫ := by
      rw [inner_sub_left, hpν, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]; ring
    have := abs_real_inner_le_norm (z - p) ν
    rw [hν, mul_one] at this
    have := (abs_le.1 this).1
    linarith
  unfold G
  rw [m_of_lt (norm_nonneg _) (by linarith), Real.lt_sqrt (by linarith)]
  have hs := norm_sq_split hν z
  constructor
  · intro h
    have : ‖z‖ ^ 2 < 9 := by nlinarith [norm_nonneg z]
    linarith
  · intro h
    have : ‖z‖ ^ 2 < 3 ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) this

theorem frontier_ball3 {p : V} (hp : p ∈ frontier (Metric.ball (0 : V) 3)) : ‖p‖ = 3 := by
  rw [frontier_ball _ (by norm_num), mem_sphere_zero_iff_norm] at hp
  exact hp

theorem lipschitz_g {ν : V} (hν : ‖ν‖ = 1) :
    LipschitzWith (4 * (1 * 1)) (fun z => G ‖perp ν z‖) :=
  lipschitz_G.comp (lipschitzWith_one_norm.comp (lipschitz_perp hν))

/-! ## Reader A -/

theorem ballLipschitzA : ConductivityClosure.BallLipschitzA := by
  refine ⟨Metric.isBounded_ball, (convex_ball (0 : V) 3).isConnected
    (Metric.nonempty_ball.2 (by norm_num)), Metric.isOpen_ball, ?_⟩
  intro p hp
  have hp3 : ‖p‖ = 3 := frontier_ball3 hp
  refine ⟨1, one_pos, (1 / 3 : ℝ) • p, unit_of hp3, fun z => G ‖perp ((1 / 3 : ℝ) • p) z‖, _,
    lipschitz_g (unit_of hp3), fun x t => by simp only [perp_add_smul (unit_of hp3)], ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hx, hxp⟩
    refine ⟨hxp, ?_⟩
    have hxp' : ‖x - p‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hxp
    have hx' : ‖x‖ < 3 := by
      have h' : x ∈ Metric.ball (0 : V) 3 := hx
      rwa [Metric.mem_ball, dist_zero_right] at h'
    exact (core hp3 hxp').1 hx'
  · rintro ⟨hxp, h⟩
    refine ⟨?_, hxp⟩
    have hxp' : ‖x - p‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hxp
    show x ∈ Metric.ball (0 : V) 3
    rw [Metric.mem_ball, dist_zero_right]
    exact (core hp3 hxp').2 h

/-! ## Reader B -/

theorem lipschitz_h : LipschitzWith (4 * 1) (fun y : V => G ‖y‖ - 3) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_sub_right]
  exact (lipschitz_G.comp lipschitzWith_one_norm).dist_le_mul a b

theorem perp_of_boundary {p : V} (hp : ‖p‖ = 3) (x : V) :
    perp ((1 / 3 : ℝ) • p) (x - p) = perp ((1 / 3 : ℝ) • p) x := by
  have hpν : (3 : ℝ) • ((1 / 3 : ℝ) • p) = p := by rw [smul_smul]; norm_num
  have h0 : perp ((1 / 3 : ℝ) • p) p = 0 := by
    have := perp_smul_self (unit_of hp) 3
    rwa [hpν] at this
  rw [perp_sub, h0, sub_zero]

theorem inner_of_boundary {p : V} (hp : ‖p‖ = 3) (x : V) :
    ⟪x - p, (1 / 3 : ℝ) • p⟫ = ⟪x, (1 / 3 : ℝ) • p⟫ - 3 := by
  simp only [inner_sub_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
  ring

theorem ballLipschitzB : ConductivityClosure.BallLipschitzB := by
  refine ⟨Metric.isBounded_ball, Metric.isOpen_ball, (convex_ball (0 : V) 3).isConnected
    (Metric.nonempty_ball.2 (by norm_num)), ?_⟩
  intro p hp
  have hp3 : ‖p‖ = 3 := frontier_ball3 hp
  refine ⟨(1 / 3 : ℝ) • p, 1, _, fun y => G ‖y‖ - 3, unit_of hp3, one_pos, lipschitz_h, ?_⟩
  intro x hxp
  have hxp' : ‖x - p‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hxp
  have e : x - p - ⟪x - p, (1 / 3 : ℝ) • p⟫ • ((1 / 3 : ℝ) • p) =
      perp ((1 / 3 : ℝ) • p) (x - p) := rfl
  rw [e, perp_of_boundary hp3, inner_of_boundary hp3, sub_lt_sub_iff_right]
  show x ∈ Metric.ball (0 : V) 3 ↔ _
  rw [Metric.mem_ball, dist_zero_right]
  exact core hp3 hxp'

/-! ## Reader C -/

def e0 : V := EuclideanSpace.single 0 1

theorem norm_e0 : ‖e0‖ = 1 := by simp [e0]

theorem inner_e0 (w : V) : ⟪w, e0⟫ = w 0 := by
  simp [e0, EuclideanSpace.inner_single_right]

theorem perp_e0_congr {y y' : V} (h : ∀ i, i ≠ (0 : Fin 3) → y i = y' i) :
    perp e0 y = perp e0 y' := by
  unfold perp
  rw [inner_e0, inner_e0]
  ext i
  by_cases hi : i = 0
  · subst hi; simp [e0]
  · simp [e0, hi, h i hi]

theorem norm_lt_one_of_box {w : V} (h0 : |w 0| < 1 / 2) (h1 : |w 1| < 1 / 2) (h2 : |w 2| < 1 / 2) :
    ‖w‖ < 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Real.sqrt_lt' one_pos]
  have a0 := abs_lt.1 h0
  have a1 := abs_lt.1 h1
  have a2 := abs_lt.1 h2
  nlinarith

theorem ballLipschitzC : ConductivityClosure.BallLipschitzC := by
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, (convex_ball (0 : V) 3).isConnected
    (Metric.nonempty_ball.2 (by norm_num)), ?_⟩
  intro p hp
  have hp3 : ‖p‖ = 3 := frontier_ball3 hp
  set ν : V := (1 / 3 : ℝ) • p with hνdef
  have hν : ‖ν‖ = 1 := unit_of hp3
  set T : V ≃ₗᵢ[ℝ] V := reflection (ℝ ∙ (ν - e0))ᗮ with hTdef
  have hTν : T ν = e0 := reflection_sub (by rw [hν, norm_e0])
  have hT0 : ∀ w : V, (T w) 0 = ⟪w, ν⟫ := by
    intro w
    rw [← inner_e0, ← hTν, LinearIsometryEquiv.inner_map_map]
  have hTperp : ∀ w : V, perp e0 (T w) = T (perp ν w) := by
    intro w
    simp only [perp, map_sub, map_smul, hTν, inner_e0, hT0]
  refine ⟨T, 0, 1 / 2, 1 / 2, _, fun w => G ‖perp e0 w‖ - 3, by norm_num, by norm_num,
    lipschitz_h.comp (lipschitz_perp norm_e0), fun y y' h => by simp only [perp_e0_congr h], ?_⟩
  intro z hbox hk
  have hzp : ‖z - p‖ < 1 := by
    rw [← LinearIsometryEquiv.norm_map T]
    exact norm_lt_one_of_box hk (hbox 1 (by decide)) (hbox 2 (by decide))
  show z ∈ Metric.ball (0 : V) 3 ↔ _
  rw [Metric.mem_ball, dist_zero_right, hT0]
  beta_reduce
  rw [hTperp, LinearIsometryEquiv.norm_map,
    perp_of_boundary hp3, inner_of_boundary hp3, sub_lt_sub_iff_right]
  exact core hp3 hzp

end BallLipschitz

/-! ## The remaining O125 readings, closed with no hypothesis -/

namespace ConductivityDensity

theorem closure_A_reading_not_dim_three : type_of% @ReaderA.reading_not_dim_three :=
  ConductivityClosure.closure_A_reading_not_dim_three densityBridge BallLipschitz.ballLipschitzA

theorem closure_A_reading_not_forall_n : type_of% @ReaderA.reading_not_forall_n :=
  ConductivityClosure.closure_A_reading_not_forall_n densityBridge BallLipschitz.ballLipschitzA

theorem closure_B_reading_not_uniqueness_all_n :
    type_of% @ReaderB.reading_not_uniqueness_all_n :=
  ConductivityClosure.closure_B_reading_not_uniqueness_all_n densityBridge
    BallLipschitz.ballLipschitzB

theorem closure_C_reading_not_for_every_n_ge_3 :
    type_of% @ReaderC.reading_not_for_every_n_ge_3 :=
  ConductivityClosure.closure_C_reading_not_for_every_n_ge_3 densityBridge weakGradUnique
    BallLipschitz.ballLipschitzC

end ConductivityDensity

#print axioms BallLipschitz.ballLipschitzA
#print axioms BallLipschitz.ballLipschitzB
#print axioms BallLipschitz.ballLipschitzC
#print axioms ConductivityDensity.closure_A_reading_not_dim_three
#print axioms ConductivityDensity.closure_A_reading_not_forall_n
#print axioms ConductivityDensity.closure_B_reading_not_uniqueness_all_n
#print axioms ConductivityDensity.closure_C_reading_not_for_every_n_ge_3
