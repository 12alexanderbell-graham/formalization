import Closure.CubicTorus

/-!
# O126: the named bridge `RegionBridge` is false as stated; its ball and tube parts proved
(target O, auditor run 2026-12-03T1628Z)

Run 2026-12-03T0028Z left the classification readings of O126 open on two named Props,
`TorusIsometryLift` and `RegionBridge` (the readings were not proved modulo them). This module:

* proves the ball and tube conjuncts of `RegionBridge` for every `V` (`region_ball`,
  `region_tube`): the quotient image of reader B's periodized open ball (tube) is exactly the
  frozen centred ball (the tube about the third axis), by choosing representatives in `[-1/2, 1/2]`;
* proves `RegionBridge` itself **false** (`not_regionBridge`): reader B's slab `{fract x₀ < V}` is
  half-open, so after the translation by `V/2` it contains `x₀ = -V/2`, whose torus coordinate has
  norm exactly `V/2`, outside the open frozen slab `{‖x₀‖ < V/2}`. The two sets differ by a
  coordinate torus (a null set), so the bridge must be stated up to a null set (as the frozen
  `CongruentAE` is), not as an equality of sets;
* proves the corrected slab conjunct exactly (`region_slab`): the image is the frozen slab plus the
  coordinate torus `{x₀ = -V/2}`, which is `torusVolume`-null (`coordTorus_null`), so the image equals
  the frozen slab almost everywhere (`region_slab_ae`); the corrected bridge `RegionBridgeAE` (ball and
  tube exact, slab a.e.) is proved (`regionBridgeAE`).

What remains of O126's classification readings: `TorusIsometryLift` and the closures themselves.

A closure built "modulo `RegionBridge`" would have rested on a false hypothesis; none was built.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace CubicClosure
open OAI.CubicTorus

noncomputable section

theorem torus_norm_sq (t : Torus) : ‖t‖ ^ 2 = ∑ i, ‖t i‖ ^ 2 := by
  rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]

theorem quotientMap_apply (x : Cover) (i : Fin 3) : quotientMap x i = ((x i : ℝ) : AddCircle (1 : ℝ)) :=
  rfl

/-- The torus norm of a coordinate is at most the distance to any integer. -/
theorem coord_norm_le (y : ℝ) (a : ℤ) : ‖((y : ℝ) : AddCircle (1 : ℝ))‖ ≤ |y - a| := by
  rw [UnitAddCircle.norm_eq]; exact round_le y a

/-- A representative of minimal absolute value. -/
theorem exists_rep (s : AddCircle (1 : ℝ)) : ∃ y : ℝ, ((y : ℝ) : AddCircle (1 : ℝ)) = s ∧ |y| = ‖s‖ := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective s
  refine ⟨u - round u, ?_, ?_⟩
  · change ((u - round u : ℝ) : AddCircle (1 : ℝ)) = (u : AddCircle (1 : ℝ))
    rw [AddCircle.coe_sub, sub_eq_self]
    have : ((round u : ℤ) : ℝ) = (round u : ℤ) • (1 : ℝ) := by simp
    rw [this, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  · change |u - round u| = ‖((u : ℝ) : AddCircle (1 : ℝ))‖
    rw [UnitAddCircle.norm_eq]

theorem lat_zero : ReaderB.lat 0 = 0 := by simp [ReaderB.lat]

theorem lat_apply (z : Fin 3 → ℤ) (i : Fin 3) : ReaderB.lat z i = z i := by
  simp [ReaderB.lat, Pi.single_apply]

/-- Ball conjunct of `RegionBridge`, for every `V`. -/
theorem region_ball (V : ℝ) : quotientMap '' ReaderB.ballR V = canonicalBall V := by
  set r := (3 * V / (4 * Real.pi)) ^ ((1 : ℝ) / 3)
  ext t
  constructor
  · rintro ⟨x, ⟨z, hz⟩, rfl⟩
    simp only [canonicalBall, Metric.mem_ball, dist_zero_right]
    refine lt_of_le_of_lt ?_ hz
    have h1 : ‖quotientMap x‖ ^ 2 ≤ ‖x - ReaderB.lat z‖ ^ 2 := by
      rw [torus_norm_sq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [quotientMap_apply, Real.norm_eq_abs, PiLp.sub_apply, lat_apply, sq_abs]
      have := coord_norm_le (x i) (z i)
      have h0 : 0 ≤ ‖((x i : ℝ) : AddCircle (1 : ℝ))‖ := norm_nonneg _
      nlinarith [abs_nonneg (x i - z i), sq_abs (x i - z i)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h1
  · intro ht
    simp only [canonicalBall, Metric.mem_ball, dist_zero_right] at ht
    choose y hy using fun i => exists_rep (t i)
    refine ⟨WithLp.toLp 2 y, ⟨0, ?_⟩, ?_⟩
    · rw [lat_zero, sub_zero]
      have : ‖(WithLp.toLp 2 y : Cover)‖ = ‖t‖ := by
        rw [EuclideanSpace.norm_eq, PiLp.norm_eq_of_L2]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [PiLp.toLp_apply, Real.norm_eq_abs]
        rw [(hy i).2]
      rw [this]; exact ht
    · ext i
      exact (hy i).1

/-- Tube conjunct of `RegionBridge` (tube about the third axis), for every `V`. -/
theorem region_tube (V : ℝ) :
    quotientMap '' ReaderB.tubeR V =
      {x : Torus | ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 < Real.sqrt (V / Real.pi) ^ 2} := by
  ext t
  constructor
  · rintro ⟨x, ⟨a, b, hab⟩, rfl⟩
    simp only [Set.mem_setOf_eq, quotientMap_apply]
    have h0 := coord_norm_le (x 0) a
    have h1 := coord_norm_le (x 1) b
    have n0 : 0 ≤ ‖((x 0 : ℝ) : AddCircle (1 : ℝ))‖ := norm_nonneg _
    have n1 : 0 ≤ ‖((x 1 : ℝ) : AddCircle (1 : ℝ))‖ := norm_nonneg _
    have s0 : ‖((x 0 : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 ≤ (x 0 - a) ^ 2 := by
      rw [← sq_abs (x 0 - a)]; exact pow_le_pow_left₀ n0 h0 2
    have s1 : ‖((x 1 : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 ≤ (x 1 - b) ^ 2 := by
      rw [← sq_abs (x 1 - b)]; exact pow_le_pow_left₀ n1 h1 2
    linarith
  · intro ht
    simp only [Set.mem_setOf_eq] at ht
    choose y hy using fun i => exists_rep (t i)
    refine ⟨WithLp.toLp 2 y, ⟨0, 0, ?_⟩, ?_⟩
    · simp only [PiLp.toLp_apply, Int.cast_zero, sub_zero]
      rw [← sq_abs (y 0), ← sq_abs (y 1), (hy 0).2, (hy 1).2]
      exact ht
    · ext i
      exact (hy i).1

/-- The translation used by `RegionBridge` for reader B's slab. -/
def slabShift (V : ℝ) : Cover := WithLp.toLp 2 (Pi.single 0 (V / 2))

theorem slabShift_zero (V : ℝ) (x : Cover) : (x - slabShift V) 0 = x 0 - V / 2 := by
  simp [slabShift]

/-- **`RegionBridge` is false as stated**: at `V = 1/2`, the origin lies in reader B's half-open
slab, and after the translation its first torus coordinate is `-1/4`, of norm exactly `1/4 = V/2`,
outside the open frozen slab. -/
theorem not_regionBridge : ¬ RegionBridge := by
  intro h
  have hs := (h (1 / 2) (by norm_num) le_rfl).2.2
  have hmem : quotientMap ((0 : Cover) - slabShift (1 / 2)) ∈ canonicalSlab (1 / 2) := by
    rw [← hs]
    refine ⟨(0 : Cover) - slabShift (1 / 2), ⟨0, ?_, rfl⟩, rfl⟩
    simp [ReaderB.slabR]
  simp only [canonicalSlab, Set.mem_setOf_eq, quotientMap_apply, slabShift_zero] at hmem
  have hn : ‖(((0 : Cover) 0 - 1 / 2 / 2 : ℝ) : AddCircle (1 : ℝ))‖ = 1 / 4 := by
    have : ((0 : Cover) 0 - 1 / 2 / 2 : ℝ) = -(1 / 4) := by simp; norm_num
    rw [this, (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by norm_num)]
    norm_num
  rw [hn] at hmem
  norm_num at hmem

theorem coe_add_int (y : ℝ) (n : ℤ) : ((y + n : ℝ) : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) := by
  rw [AddCircle.coe_add]
  have : ((n : ℤ) : ℝ) = (n : ℤ) • (1 : ℝ) := by simp
  rw [this, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

theorem shift_add (y : Cover) (V : ℝ) : (y + slabShift V) - slabShift V = y := add_sub_cancel_right _ _

/-- **Corrected slab conjunct**, exact: for `0 < V ≤ 1/2` the translated image of reader B's slab is
the open frozen slab together with the coordinate torus `{x₀ = -V/2}` (a null set). -/
theorem region_slab (V : ℝ) (hV : 0 < V) (hV2 : V ≤ 1 / 2) :
    quotientMap '' ((fun x => x - WithLp.toLp 2 (Pi.single 0 (V / 2))) '' ReaderB.slabR V) =
      canonicalSlab V ∪ {t : Torus | t 0 = ((-(V / 2) : ℝ) : AddCircle (1 : ℝ))} := by
  ext t
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    change Int.fract (x 0) < V at hx
    have h0 : quotientMap (x - slabShift V) 0 = (((Int.fract (x 0) - V / 2 : ℝ)) : AddCircle (1 : ℝ)) := by
      rw [quotientMap_apply, slabShift_zero]
      have : x 0 - V / 2 = (Int.fract (x 0) - V / 2) + (⌊x 0⌋ : ℤ) := by
        have := Int.floor_add_fract (x 0); linarith
      rw [this, coe_add_int]
    change quotientMap (x - slabShift V) ∈ _
    rcases (Int.fract_nonneg (x 0)).eq_or_lt with hf | hf
    · right
      simp only [Set.mem_setOf_eq, h0, ← hf, zero_sub]
    · left
      simp only [canonicalSlab, Set.mem_setOf_eq, h0]
      rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by
        rw [abs_le]; constructor <;> norm_num <;> linarith)]
      rw [abs_lt]; constructor <;> linarith
  · rintro (ht | ht)
    · simp only [canonicalSlab, Set.mem_setOf_eq] at ht
      choose y hy using fun i => exists_rep (t i)
      refine ⟨WithLp.toLp 2 y, ⟨WithLp.toLp 2 y + slabShift V, ?_, shift_add _ _⟩, ?_⟩
      · change Int.fract ((WithLp.toLp 2 y + slabShift V) 0) < V
        have h0 : (WithLp.toLp 2 y + slabShift V) 0 = y 0 + V / 2 := by simp [slabShift]
        have hy0 : |y 0| < V / 2 := by rw [(hy 0).2]; exact ht
        rw [abs_lt] at hy0
        rw [h0, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
        linarith
      · ext i
        exact (hy i).1
    · simp only [Set.mem_setOf_eq] at ht
      choose y hy using fun i => exists_rep (t i)
      let y' := Function.update y 0 (-(V / 2))
      refine ⟨WithLp.toLp 2 y', ⟨WithLp.toLp 2 y' + slabShift V, ?_, shift_add _ _⟩, ?_⟩
      · change Int.fract ((WithLp.toLp 2 y' + slabShift V) 0) < V
        have h0 : (WithLp.toLp 2 y' + slabShift V) 0 = 0 := by simp [slabShift, y']
        rw [h0, Int.fract_zero]; exact hV
      · ext i
        by_cases hi : i = 0
        · subst hi
          change ((y' 0 : ℝ) : AddCircle (1 : ℝ)) = t 0
          simp only [y', Function.update_self]; exact ht.symm
        · change ((y' i : ℝ) : AddCircle (1 : ℝ)) = t i
          simp only [y', Function.update_of_ne hi]; exact (hy i).1

/-- A coordinate hyperplane of the cover is Lebesgue-null. -/
theorem hyperplane_null (a : ℝ) : volume {x : Cover | x 0 = a} = 0 := by
  have hm : MeasurableSet {x : Cover | x 0 = a} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have h := (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage hm.nullMeasurableSet
  rw [← h]
  have : (WithLp.toLp 2 : (Fin 3 → ℝ) → Cover) ⁻¹' {x : Cover | x 0 = a} = {y : Fin 3 → ℝ | y 0 = a} := by
    ext y; simp
  rw [this, MeasureTheory.volume_pi]
  exact Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) (0 : Fin 3) a

/-- A coordinate torus `{t₀ = c}` is `torusVolume`-null. -/
theorem coordTorus_null (c : AddCircle (1 : ℝ)) : torusVolume {t : Torus | t 0 = c} = 0 := by
  obtain ⟨c', rfl⟩ := QuotientAddGroup.mk_surjective c
  have hm : MeasurableSet {t : Torus | t 0 = ((c' : ℝ) : AddCircle (1 : ℝ))} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have hq : Measurable quotientMap := by
    unfold quotientMap; fun_prop
  rw [torusVolume, Measure.map_apply hq hm]
  have hsub : quotientMap ⁻¹' {t : Torus | t 0 = ((c' : ℝ) : AddCircle (1 : ℝ))} ⊆
      ⋃ n : ℤ, {x : Cover | x 0 = c' + n} := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_setOf_eq, quotientMap_apply] at hx
    have h0 : (((x 0 - c' : ℝ)) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, hx, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    simp only [Set.mem_setOf_eq]
    simp only [zsmul_eq_mul, mul_one] at hn
    linarith
  have hnull : volume (quotientMap ⁻¹' {t : Torus | t 0 = ((c' : ℝ) : AddCircle (1 : ℝ))}) = 0 :=
    measure_mono_null hsub (measure_iUnion_null fun n => hyperplane_null _)
  exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans hnull.le)

/-- **Slab conjunct up to a null set**: for `0 < V ≤ 1/2` the translated image of reader B's slab
equals the frozen slab `torusVolume`-almost everywhere (the form the frozen `CongruentAE` uses). -/
theorem region_slab_ae (V : ℝ) (hV : 0 < V) (hV2 : V ≤ 1 / 2) :
    quotientMap '' ((fun x => x - WithLp.toLp 2 (Pi.single 0 (V / 2))) '' ReaderB.slabR V)
      =ᵐ[torusVolume] canonicalSlab V := by
  rw [region_slab V hV hV2]
  exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr (coordTorus_null _))

/-- The corrected bridge: `RegionBridge` with its slab conjunct up to a `torusVolume`-null set. -/
def RegionBridgeAE : Prop :=
  ∀ V : ℝ, 0 < V → V ≤ 1 / 2 →
    quotientMap '' ReaderB.ballR V = canonicalBall V ∧
    quotientMap '' ReaderB.tubeR V = {x : Torus | ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 < Real.sqrt (V / Real.pi) ^ 2} ∧
    quotientMap '' ((fun x => x - WithLp.toLp 2 (Pi.single 0 (V / 2))) '' ReaderB.slabR V)
      =ᵐ[torusVolume] canonicalSlab V

theorem regionBridgeAE : RegionBridgeAE :=
  fun V hV hV2 => ⟨region_ball V, region_tube V, region_slab_ae V hV hV2⟩

end

end CubicClosure

#print axioms CubicClosure.region_ball
#print axioms CubicClosure.region_tube
#print axioms CubicClosure.not_regionBridge
#print axioms CubicClosure.region_slab
#print axioms CubicClosure.region_slab_ae
#print axioms CubicClosure.regionBridgeAE
