import Closure.CubicTorusClassCore

/-!
# O126: reader A's classification readings (target O, run 2026-12-03T1828Z)

Closed against the frozen `unit_cubic_isoperimetric` (through `minimizer_B_iff` of the shared core):
* `closure_A_reading_classification`, `closure_A_reading_listed_are_minimizers`,
  `closure_A_reading_both_types_at_endpoints`.
* Bridges: `lift (torusImage g R) = g '' lift R` for lift-class `g` (`liftA_torusImage`); a shortest
  lattice vector is `±eᵢ` (`shortest_iff`); reader A's ball, tube (any axis, any centre; distance to
  the line through `Metric.infDist_lt_iff`) and closed slab lift exactly (ball, tube) or up to the
  null boundary hyperplanes (slab) to lift-class images of reader B's regions (`listed_lift`).

**`ReaderA.reading_no_further_equality_cases` is false as stated**
(`not_closure_A_reading_no_further_equality_cases`, standard axioms only, no use of the frozen
theorem): its `←` direction would make every set a.e. equal to a listed ball a reader-A minimizer,
but reader A's minimizers have Borel-measurable lifts and there are only `𝔠` Borel sets against
`2 ^ 𝔠` null modifications of the ball inside one coordinate torus. A reading defect (reader A's
measurability convention against its own a.e. congruence), not a defect of OpenAI's statement,
whose `FinitePerimeter` asks only null-measurability. What holds: `no_further_of_measurable`, the
iff for every `S` with measurable lift.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace CubicClosure
open OAI.CubicTorus

noncomputable section

/-! ### Reader A's lifts -/

theorem liftA_proj_image {L : Set Cover} (hL : Saturated L) :
    ReaderA.lift (ReaderA.proj '' L) = L := by
  ext x; constructor
  · rintro ⟨y, hy, hyx⟩
    exact hL y x (q_eq_of_projA hyx) hy
  · intro hx; exact ⟨x, hx, rfl⟩

theorem liftA_proj_image' (K : Set Cover) :
    ReaderA.lift (ReaderA.proj '' K) = {x | ∃ y ∈ K, quotientMap y = quotientMap x} := by
  ext x; constructor
  · rintro ⟨y, hy, hyx⟩
    exact ⟨y, hy, q_eq_of_projA hyx⟩
  · rintro ⟨y, hy, hyx⟩
    exact ⟨y, hy, projA_eq_of hyx⟩

theorem liftA_torusImage {g : Cover ≃ᵢ Cover} (hg : ReaderA.IsTorusIsometryLift g)
    (R : Set ReaderA.Torus) : ReaderA.lift (ReaderA.torusImage g R) = g '' ReaderA.lift R :=
  liftA_proj_image (saturated_isom_image hg (saturated_liftA R))

theorem q_eq_iff_lv (x y : Cover) :
    quotientMap y = quotientMap x ↔ ∃ n : Fin 3 → ℤ, y = x + latticeVector n := by
  constructor
  · intro h
    rw [q_eq_iff] at h
    choose n hn using h
    exact ⟨n, by ext i; simp [latticeVector]; linarith [hn i]⟩
  · rintro ⟨n, rfl⟩; exact q_add_lattice x n

/-- Reader A's minimizers are the frozen minimizers, through the lift. -/
theorem isMinA_iff_frozen {V : ℝ} (hV : V ∈ Ioo (0 : ℝ) 1) (S : Set ReaderA.Torus)
    (hS : MeasurableSet (ReaderA.lift S)) :
    ReaderA.IsMinimizer V S ↔ IsMinimizerAt V (quotientMap '' ReaderA.lift S) := by
  rw [isMinA_iff]; exact bridgeA.rmin_iff hV hS

theorem lift_q_image_liftA (S : Set ReaderA.Torus) :
    quotientMap ⁻¹' (quotientMap '' ReaderA.lift S) = ReaderA.lift S :=
  preimage_image_q (saturated_liftA S)

/-! ### Listed regions of reader A lift to reader B's regions -/

theorem liftA_ball (V : ℝ) (c : Cover) :
    ReaderA.lift (ReaderA.ballRegion c ((3 * V / (4 * Real.pi)) ^ ((1 : ℝ) / 3))) =
      IsometryEquiv.addRight c '' ReaderB.ballR V := by
  rw [ReaderA.ballRegion, liftA_proj_image', isom_image_eq_preimage]
  ext x
  simp only [mem_setOf_eq, Metric.mem_ball, dist_eq_norm, mem_preimage, ReaderB.ballR,
    IsometryEquiv.addRight_symm, lat_eq]
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨n, rfl⟩ := (q_eq_iff_lv x y).1 hyx
    refine ⟨-n, ?_⟩
    convert hy using 2
    have : latticeVector (-n) = -latticeVector n := by ext i; simp [latticeVector]
    rw [this]; simp; abel
  · rintro ⟨z, hz⟩
    refine ⟨x - latticeVector z, ?_, ?_⟩
    · convert hz using 2; simp; abel
    · rw [q_eq_iff_lv]
      exact ⟨-z, by
        have : latticeVector (-z) = -latticeVector z := by ext i; simp [latticeVector]
        rw [this, sub_eq_add_neg]⟩


/-! ### Shortest lattice vectors are signed unit vectors -/

/-- The unit coordinate vector. -/
abbrev ev (i : Fin 3) : Cover := EuclideanSpace.single i (1 : ℝ)

theorem ev_mem (i : Fin 3) : ev i ∈ ReaderA.lattice := by
  intro j
  by_cases h : j = i
  · subst h; exact ⟨1, by simp⟩
  · exact ⟨0, by simp [h]⟩

theorem ev_ne (i : Fin 3) : ev i ≠ 0 := by
  intro h
  have := congrArg (fun v : Cover => v i) h
  simp at this

theorem norm_ev (i : Fin 3) : ‖ev i‖ = 1 := by simp

theorem shortest_iff (u : Cover) (hu : ReaderA.IsShortestLatticeVector u) :
    ∃ (i : Fin 3) (s : ℝ), (s = 1 ∨ s = -1) ∧ u = s • ev i := by
  obtain ⟨hl, hne, hmin⟩ := hu
  have hle : ‖u‖ ≤ 1 := by
    have := hmin (ev 0) (ev_mem 0) (ev_ne 0); rwa [norm_ev] at this
  choose m hm using hl
  have hsq : ‖u‖ ^ 2 = (m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 + (m 2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, hm]
  have hsumR : (m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 + (m 2 : ℝ) ^ 2 ≤ 1 := by
    rw [← hsq]; nlinarith [norm_nonneg u]
  have hsum : (m 0) ^ 2 + (m 1) ^ 2 + (m 2) ^ 2 ≤ 1 := by exact_mod_cast hsumR
  have hu' : u = WithLp.toLp 2 (fun j => (m j : ℝ)) := by ext j; simp [hm]
  have b0 : -1 ≤ m 0 ∧ m 0 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (m 1), sq_nonneg (m 2), sq_nonneg (m 0 + 1),
      sq_nonneg (m 0 - 1)]
  have b1 : -1 ≤ m 1 ∧ m 1 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (m 0), sq_nonneg (m 2), sq_nonneg (m 1 + 1),
      sq_nonneg (m 1 - 1)]
  have b2 : -1 ≤ m 2 ∧ m 2 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (m 1), sq_nonneg (m 0), sq_nonneg (m 2 + 1),
      sq_nonneg (m 2 - 1)]
  have key : ∀ a b c : ℤ, -1 ≤ a → a ≤ 1 → -1 ≤ b → b ≤ 1 → -1 ≤ c → c ≤ 1 →
      a ^ 2 + b ^ 2 + c ^ 2 ≤ 1 → ¬ (a = 0 ∧ b = 0 ∧ c = 0) →
      ((a = 1 ∨ a = -1) ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ (b = 1 ∨ b = -1) ∧ c = 0) ∨
      (a = 0 ∧ b = 0 ∧ (c = 1 ∨ c = -1)) := by
    intro a b c ha1 ha2 hb1 hb2 hc1 hc2 hs hnz
    interval_cases a <;> interval_cases b <;> interval_cases c <;> simp_all
  have hnz : ¬ (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0) := by
    rintro ⟨h0, h1, h2⟩
    apply hne
    ext j; fin_cases j <;> simp [hm, h0, h1, h2]
  have hfun : ∀ (i : Fin 3) (s : ℤ), (s = 1 ∨ s = -1) → (∀ j, m j = if j = i then s else 0) →
      ∃ (i : Fin 3) (s : ℝ), (s = 1 ∨ s = -1) ∧ u = s • ev i := by
    intro i s hs hj
    refine ⟨i, s, by rcases hs with rfl | rfl <;> simp, ?_⟩
    ext j
    rw [hm j, hj j]
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  rcases key _ _ _ b0.1 b0.2 b1.1 b1.2 b2.1 b2.2 hsum hnz with
    ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · exact hfun 0 (m 0) ha (fun j => by fin_cases j <;> simp [hb, hc])
  · exact hfun 1 (m 1) hb (fun j => by fin_cases j <;> simp [ha, hc])
  · exact hfun 2 (m 2) hc (fun j => by fin_cases j <;> simp [ha, hb])

theorem shortest_ev (i : Fin 3) : ReaderA.IsShortestLatticeVector (ev i) := by
  refine ⟨ev_mem i, ev_ne i, fun w hw hw0 => ?_⟩
  rw [norm_ev]
  obtain ⟨n, rfl⟩ := (mem_lattice_iff w).1 hw
  refine ivec_norm_ge_one n ?_
  rintro rfl; exact hw0 ivec_zero


/-! ### Tubes -/

theorem norm_lt_iff_sq {v : Cover} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ‖v‖ < ρ ↔ ∑ j, (v j) ^ 2 < ρ ^ 2 := by
  rw [← sq_lt_sq₀ (norm_nonneg _) hρ, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- The two coordinates transverse to axis `i`, through `σ = swap 2 i`. -/
theorem transverse_sum (i : Fin 3) (f : Fin 3 → ℝ) :
    ∑ j, f j = f i + (f (Equiv.swap 2 i 0) + f (Equiv.swap 2 i 1)) := by
  fin_cases i <;> simp [Fin.sum_univ_three, Equiv.swap_apply_def] <;> ring

theorem exists_line_iff (w : Cover) (i : Fin 3) (s : ℝ) (hs : s = 1 ∨ s = -1) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    (∃ t : ℝ, ‖w - t • (s • ev i)‖ < ρ) ↔
      (w (Equiv.swap 2 i 0)) ^ 2 + (w (Equiv.swap 2 i 1)) ^ 2 < ρ ^ 2 := by
  have hσ0 : Equiv.swap 2 i 0 ≠ i := by fin_cases i <;> decide
  have hσ1 : Equiv.swap 2 i 1 ≠ i := by fin_cases i <;> decide
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hcoord : ∀ t : ℝ, ∀ j, (w - t • (s • ev i)) j = w j - (if j = i then t * s else 0) := by
    intro t j; by_cases h : j = i
    · subst h; simp
    · simp [h]
  constructor
  · rintro ⟨t, ht⟩
    rw [norm_lt_iff_sq hρ, transverse_sum i] at ht
    simp only [hcoord, if_neg hσ0, if_neg hσ1, sub_zero] at ht
    nlinarith [sq_nonneg (w i - (if i = i then t * s else 0))]
  · intro h
    refine ⟨w i * s, ?_⟩
    rw [norm_lt_iff_sq hρ, transverse_sum i]
    have : w i - w i * s * s = 0 := by rw [mul_assoc, hs2, mul_one, sub_self]
    simp only [hcoord, if_neg hσ0, if_neg hσ1, sub_zero, ↓reduceIte, this]
    simpa using h

/-- The isometry carrying reader B's tube (third axis, through `0`) to the tube through `c` along
axis `i`. -/
def tubeIso (i : Fin 3) (c : Cover) : Cover ≃ᵢ Cover :=
  (permIso (Equiv.swap 2 i)).trans (IsometryEquiv.addRight c)

theorem lift_tubeIso (i : Fin 3) (c : Cover) : ReaderA.IsTorusIsometryLift (tubeIso i c) :=
  lift_trans (lift_permIso _) (lift_addRight c)

theorem tubeIso_symm_apply (i : Fin 3) (c x : Cover) (j : Fin 3) :
    (tubeIso i c).symm x j = (x - c) (Equiv.swap 2 i j) := by
  simp only [tubeIso, IsometryEquiv.symm_trans_apply, IsometryEquiv.addRight_symm]
  rw [permIso_symm_apply]
  simp [sub_eq_add_neg]

theorem liftA_tube (V : ℝ) (c : Cover) (i : Fin 3) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ReaderA.lift (ReaderA.tubeRegion c (s • ev i) (Real.sqrt (V / Real.pi))) =
      tubeIso i c '' ReaderB.tubeR V := by
  set ρ := Real.sqrt (V / Real.pi)
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have h01 : Equiv.swap 2 i 0 ≠ Equiv.swap 2 i 1 := by
    intro h; exact absurd ((Equiv.swap 2 i).injective h) (by decide)
  rw [ReaderA.tubeRegion, liftA_proj_image', isom_image_eq_preimage]
  ext x
  simp only [mem_setOf_eq, mem_preimage, ReaderB.tubeR, tubeIso_symm_apply]
  have hline : ∀ y : Cover, Metric.infDist y (range fun t : ℝ => c + t • (s • ev i)) < ρ ↔
      ∃ t : ℝ, ‖(y - c) - t • (s • ev i)‖ < ρ := by
    intro y
    rw [Metric.infDist_lt_iff (range_nonempty _)]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, ht⟩
      refine ⟨t, ?_⟩
      rw [dist_eq_norm] at ht
      rw [sub_sub]; exact ht
    · rintro ⟨t, ht⟩
      refine ⟨_, ⟨t, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      show ‖y - (c + t • (s • ev i))‖ < ρ
      rw [← sub_sub]; exact ht
  simp only [hline, exists_line_iff _ i s hs hρ]
  set σ := Equiv.swap 2 i
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨n, rfl⟩ := (q_eq_iff_lv x y).1 hyx
    refine ⟨-n (σ 0), -n (σ 1), ?_⟩
    convert hy using 3 <;> simp [lv_apply] <;> ring
  · rintro ⟨a, b, hab⟩
    let n : Fin 3 → ℤ := fun j => if j = σ 0 then -a else if j = σ 1 then -b else 0
    refine ⟨x + latticeVector n, ?_, q_add_lattice x n⟩
    have e0 : n (σ 0) = -a := by simp [n]
    have e1 : n (σ 1) = -b := by simp [n, Ne.symm h01]
    convert hab using 3 <;> simp [lv_apply, e0, e1] <;> ring


/-! ### Slabs -/

theorem hyperplane_null' (i : Fin 3) (a : ℝ) : volume {x : Cover | x i = a} = 0 := by
  have hm : MeasurableSet {x : Cover | x i = a} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have h := (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage hm.nullMeasurableSet
  rw [← h]
  have : (WithLp.toLp 2 : (Fin 3 → ℝ) → Cover) ⁻¹' {x : Cover | x i = a} =
      {y : Fin 3 → ℝ | y i = a} := by
    ext y; simp
  rw [this, MeasureTheory.volume_pi]
  exact Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) i a

/-- The isometry carrying reader B's slab `{fract x₀ < V}` to `{fract (xᵢ - a) < V}`. -/
def slabIsoA (i : Fin 3) (a : ℝ) : Cover ≃ᵢ Cover :=
  (permIso (Equiv.swap 0 i)).trans (IsometryEquiv.addRight (a • ev i))

theorem lift_slabIsoA (i : Fin 3) (a : ℝ) : ReaderA.IsTorusIsometryLift (slabIsoA i a) :=
  lift_trans (lift_permIso _) (lift_addRight _)

theorem slabIsoA_image (i : Fin 3) (a V : ℝ) :
    slabIsoA i a '' ReaderB.slabR V = {x : Cover | Int.fract (x i - a) < V} := by
  rw [isom_image_eq_preimage]
  ext x
  simp only [mem_preimage, ReaderB.slabR, mem_setOf_eq, slabIsoA,
    IsometryEquiv.symm_trans_apply, IsometryEquiv.addRight_symm]
  rw [permIso_symm_apply]
  simp [sub_eq_add_neg]

theorem liftA_slab_eq (i : Fin 3) (a V : ℝ) :
    ReaderA.lift (ReaderA.slabRegion i a V) =
      {x : Cover | ∃ k : ℤ, a ≤ x i + k ∧ x i + k ≤ a + V} := by
  rw [ReaderA.slabRegion, liftA_proj_image']
  ext x
  simp only [mem_setOf_eq]
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨n, rfl⟩ := (q_eq_iff_lv x y).1 hyx
    exact ⟨n i, by simpa [lv_apply] using hy⟩
  · rintro ⟨k, hk⟩
    refine ⟨x + k • ev i, ?_, ?_⟩
    · have : (x + k • ev i) i = x i + k := by simp
      rw [this]; exact hk
    · rw [q_eq_iff_lv]
      refine ⟨fun j => if j = i then k else 0, ?_⟩
      ext j; by_cases h : j = i
      · subst h; simp [latticeVector]
      · simp [latticeVector, h]

theorem measurable_liftA_slab (i : Fin 3) (a V : ℝ) :
    MeasurableSet (ReaderA.lift (ReaderA.slabRegion i a V)) := by
  rw [liftA_slab_eq]
  have : {x : Cover | ∃ k : ℤ, a ≤ x i + k ∧ x i + k ≤ a + V} =
      ⋃ k : ℤ, ({x : Cover | a ≤ x i + k} ∩ {x : Cover | x i + k ≤ a + V}) := by
    ext x; simp
  rw [this]
  exact MeasurableSet.iUnion fun k =>
    (measurableSet_le measurable_const (by fun_prop)).inter
      (measurableSet_le (by fun_prop) measurable_const)

theorem liftA_slab_ae (i : Fin 3) (a : ℝ) {V : ℝ} (hV0 : 0 < V) (hV1 : V ≤ 1 / 2) :
    ReaderA.lift (ReaderA.slabRegion i a V) =ᵐ[volume] slabIsoA i a '' ReaderB.slabR V := by
  rw [liftA_slab_eq, slabIsoA_image, ae_eq_set]
  constructor
  · refine measure_mono_null ?_ (measure_iUnion_null fun k : ℤ => hyperplane_null' i (a + V - k))
    rintro x ⟨⟨k, hk1, hk2⟩, hx⟩
    simp only [mem_setOf_eq, not_lt] at hx
    refine mem_iUnion.2 ⟨k, ?_⟩
    simp only [mem_setOf_eq]
    by_contra hne
    have hlt : x i + k < a + V := lt_of_le_of_ne hk2 (fun h => hne (by linarith))
    have hf : Int.fract (x i - a) = x i - a + k := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, -k, by push_cast; ring⟩
    linarith
  · refine measure_mono_null ?_ (measure_empty (μ := volume))
    rintro x ⟨hx, hx'⟩
    simp only [mem_setOf_eq] at hx
    apply hx'
    refine ⟨-⌊x i - a⌋, ?_, ?_⟩
    · have := Int.fract_nonneg (x i - a)
      rw [Int.fract] at this
      push_cast; linarith
    · rw [Int.fract] at hx
      push_cast; linarith


/-! ### Listed regions: lift form -/

/-- Every listed region of reader A lifts, up to a null set, to a lift-class isometric image of the
matching region of reader B, and its lift is measurable. -/
theorem listed_lift {V : ℝ} (hV1 : V ≤ 1 / 2) {R : Set ReaderA.Torus}
    (hR : ReaderA.ListedRegion V R) :
    MeasurableSet (ReaderA.lift R) ∧ ∃ h : Cover ≃ᵢ Cover, ReaderA.IsTorusIsometryLift h ∧
      ((0 < V ∧ V ≤ 4 * Real.pi / 81 ∧ ReaderA.lift R =ᵐ[volume] h '' ReaderB.ballR V) ∨
       (4 * Real.pi / 81 ≤ V ∧ V ≤ 1 / Real.pi ∧
          ReaderA.lift R =ᵐ[volume] h '' ReaderB.tubeR V) ∨
       (1 / Real.pi ≤ V ∧ ReaderA.lift R =ᵐ[volume] h '' ReaderB.slabR V)) := by
  rcases hR with ⟨h0, h1, c, rfl⟩ | ⟨h0, h1, c, u, hu, rfl⟩ | ⟨h0, h1, i, a, rfl⟩
  · rw [liftA_ball]
    refine ⟨?_, IsometryEquiv.addRight c, lift_addRight c, Or.inl ⟨h0, h1, Filter.EventuallyEq.rfl⟩⟩
    rw [isom_image_eq_preimage]
    exact (IsometryEquiv.addRight c).symm.continuous.measurable (goodB_ballR V).1
  · obtain ⟨i, s, hs, rfl⟩ := shortest_iff u hu
    rw [liftA_tube V c i s hs]
    refine ⟨?_, tubeIso i c, lift_tubeIso i c,
      Or.inr (Or.inl ⟨h0, h1, Filter.EventuallyEq.rfl⟩)⟩
    rw [isom_image_eq_preimage]
    exact (tubeIso i c).symm.continuous.measurable (goodB_tubeR V).1
  · have hVpos : 0 < V := lt_of_lt_of_le (by positivity) h0
    exact ⟨measurable_liftA_slab i a V, slabIsoA i a, lift_slabIsoA i a,
      Or.inr (Or.inr ⟨h0, liftA_slab_ae i a hVpos hV1⟩)⟩

/-- A reader-A set whose lift is a.e. a lift-class image of a measurable listed lift. -/
theorem aeq_compose {S R : Set ReaderA.Torus} {g h : Cover ≃ᵢ Cover}
    (hg : ReaderA.IsTorusIsometryLift g) (hh : ReaderA.IsTorusIsometryLift h) {B : Set Cover}
    (hR : ReaderA.lift R =ᵐ[volume] h '' B) (hS : ReaderA.lift S =ᵐ[volume] g '' B) :
    ReaderA.AEEqTorus S (ReaderA.torusImage (h.symm.trans g) R) := by
  unfold ReaderA.AEEqTorus
  rw [liftA_torusImage (lift_trans (lift_symm' hh) hg)]
  refine hS.trans ?_
  have := isom_image_ae (g := h.symm.trans g) hR
  have e : (h.symm.trans g) '' (h '' B) = g '' B := by
    rw [image_image]; congr 1; funext x; simp
  rw [e] at this
  exact this.symm

theorem hVIoo {V : ℝ} (hV0 : 0 < V) (hV1 : V ≤ 1 / 2) : V ∈ Ioo (0 : ℝ) 1 :=
  ⟨hV0, by linarith⟩

/-! ### The closures -/

theorem closure_A_reading_classification : type_of% @ReaderA.reading_classification := by
  intro V hV0 hV1 S hS
  have hm : MeasurableSet (ReaderA.lift S) := hS.1.1
  have hmin := (isMinA_iff_frozen (hVIoo hV0 hV1) S hm).1 hS
  rw [minimizer_B_iff hV0 hV1, lift_q_image_liftA] at hmin
  set r := (3 * V / (4 * Real.pi)) ^ ((1 : ℝ) / 3)
  rcases hmin with ⟨hle, g, hg, hae⟩ | ⟨h1, h2, g, hg, hae⟩ | ⟨h1, g, hg, hae⟩
  · refine ⟨(IsometryEquiv.addRight (0 : Cover)).symm.trans g,
      lift_trans (lift_symm' (lift_addRight 0)) hg, ReaderA.ballRegion 0 r,
      Or.inl ⟨hV0, hle, 0, rfl⟩, ?_⟩
    exact aeq_compose hg (lift_addRight 0) (by rw [liftA_ball]) hae
  · refine ⟨(tubeIso 0 0).symm.trans g, lift_trans (lift_symm' (lift_tubeIso 0 0)) hg,
      ReaderA.tubeRegion 0 ((1 : ℝ) • ev 0) (Real.sqrt (V / Real.pi)),
      Or.inr (Or.inl ⟨h1, h2, 0, (1 : ℝ) • ev 0, by rw [one_smul]; exact shortest_ev 0, rfl⟩), ?_⟩
    exact aeq_compose hg (lift_tubeIso 0 0) (by rw [liftA_tube V 0 0 1 (Or.inl rfl)]) hae
  · refine ⟨(slabIsoA 0 0).symm.trans g, lift_trans (lift_symm' (lift_slabIsoA 0 0)) hg,
      ReaderA.slabRegion 0 0 V, Or.inr (Or.inr ⟨h1, hV1, 0, 0, rfl⟩), ?_⟩
    exact aeq_compose hg (lift_slabIsoA 0 0) (liftA_slab_ae 0 0 hV0 hV1) hae

/-- A reader-A set with measurable lift, congruent (lift-class isometry, null set) to a listed
region, is a reader-A minimizer. -/
theorem minimizer_of_listed {V : ℝ} (hV0 : 0 < V) (hV1 : V ≤ 1 / 2) (S : Set ReaderA.Torus)
    (hSm : MeasurableSet (ReaderA.lift S)) {g : Cover ≃ᵢ Cover}
    (hg : ReaderA.IsTorusIsometryLift g) {R : Set ReaderA.Torus} (hR : ReaderA.ListedRegion V R)
    (hSR : ReaderA.AEEqTorus S (ReaderA.torusImage g R)) : ReaderA.IsMinimizer V S := by
  rw [isMinA_iff_frozen (hVIoo hV0 hV1) S hSm, minimizer_B_iff hV0 hV1, lift_q_image_liftA]
  unfold ReaderA.AEEqTorus at hSR
  rw [liftA_torusImage hg] at hSR
  obtain ⟨-, h, hh, hcase⟩ := listed_lift hV1 hR
  have comp : ∀ B : Set Cover, ReaderA.lift R =ᵐ[volume] h '' B →
      ReaderA.lift S =ᵐ[volume] (h.trans g) '' B := by
    intro B hB
    refine hSR.trans ?_
    have := isom_image_ae (g := g) hB
    rw [image_image] at this
    exact this
  rcases hcase with ⟨-, a, hB⟩ | ⟨a, b, hB⟩ | ⟨a, hB⟩
  · exact Or.inl ⟨a, h.trans g, lift_trans hh hg, comp _ hB⟩
  · exact Or.inr (Or.inl ⟨a, b, h.trans g, lift_trans hh hg, comp _ hB⟩)
  · exact Or.inr (Or.inr ⟨a, h.trans g, lift_trans hh hg, comp _ hB⟩)

theorem closure_A_reading_listed_are_minimizers :
    type_of% @ReaderA.reading_listed_are_minimizers := by
  intro V hV0 hV1 R hR
  refine minimizer_of_listed hV0 hV1 R (listed_lift hV1 hR).1 lift_refl hR ?_
  unfold ReaderA.AEEqTorus
  rw [liftA_torusImage lift_refl]
  have e : (IsometryEquiv.refl Cover : Cover → Cover) '' ReaderA.lift R = ReaderA.lift R :=
    image_id _
  rw [e]

theorem pi_bounds : 4 * Real.pi / 81 ≤ 1 / Real.pi ∧ 1 / Real.pi ≤ 1 / 2 ∧
    0 < 4 * Real.pi / 81 ∧ 4 * Real.pi / 81 ≤ 1 / 2 ∧ 0 < 1 / Real.pi := by
  have h3 := Real.pi_gt_three
  have h4 := Real.pi_lt_d2
  have hp : 0 < Real.pi := Real.pi_pos
  refine ⟨?_, ?_, by positivity, by linarith, by positivity⟩
  · rw [div_le_div_iff₀ (by norm_num) hp]; nlinarith
  · rw [div_le_div_iff₀ hp (by norm_num)]; linarith

theorem closure_A_reading_both_types_at_endpoints :
    type_of% @ReaderA.reading_both_types_at_endpoints := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := pi_bounds
  refine ⟨⟨_, ⟨0, rfl⟩, closure_A_reading_listed_are_minimizers _ b3 b4 _
      (Or.inl ⟨b3, le_rfl, 0, rfl⟩)⟩,
    ⟨_, ⟨0, ev 0, shortest_ev 0, rfl⟩, closure_A_reading_listed_are_minimizers _ b3 b4 _
      (Or.inr (Or.inl ⟨le_rfl, b1, 0, ev 0, shortest_ev 0, rfl⟩))⟩,
    ⟨_, ⟨0, ev 0, shortest_ev 0, rfl⟩, closure_A_reading_listed_are_minimizers _ b5 b2 _
      (Or.inr (Or.inl ⟨b1, le_rfl, 0, ev 0, shortest_ev 0, rfl⟩))⟩,
    ⟨_, ⟨0, 0, rfl⟩, closure_A_reading_listed_are_minimizers _ b5 b2 _
      (Or.inr (Or.inr ⟨le_rfl, b2, 0, 0, rfl⟩))⟩⟩

/-- Reader A's "no further equality cases" for sets with a measurable lift (reader A's minimizers
have one by definition). -/
theorem no_further_of_measurable (V : ℝ) (hV0 : 0 < V) (hV1 : V ≤ 1 / 2) (S : Set ReaderA.Torus)
    (hSm : MeasurableSet (ReaderA.lift S)) :
    ReaderA.IsMinimizer V S ↔
      ∃ g : ReaderA.E3 ≃ᵢ ReaderA.E3, ReaderA.IsTorusIsometryLift g ∧
        ∃ R : Set ReaderA.Torus, ReaderA.ListedRegion V R ∧
          ReaderA.AEEqTorus S (ReaderA.torusImage g R) := by
  constructor
  · exact closure_A_reading_classification V hV0 hV1 S
  · rintro ⟨g, hg, R, hR, hSR⟩
    exact minimizer_of_listed hV0 hV1 S hSm hg hR hSR


/-! ### Reader A's "no further equality cases" is false as stated

Reader A's minimizers must have a Borel-measurable lift (`FinitePerimeter`), but its iff lets `S`
range over every set congruent to a listed region up to a Lebesgue-null set. Lebesgue measure on
Borel sets is not complete: there are at most `𝔠` Borel sets, but `2 ^ 𝔠` sets of the form
"ball ∪ (a subset of a null coordinate torus)", all a.e. equal to the ball. So some such set is not
measurable, hence not a reader-A minimizer, although it is congruent to the listed ball. -/

theorem saturated_union {A B : Set Cover} (hA : Saturated A) (hB : Saturated B) :
    Saturated (A ∪ B) := fun x y h hx =>
  hx.elim (fun h1 => Or.inl (hA x y h h1)) (fun h2 => Or.inr (hB x y h h2))

theorem card_measurableSet_cover :
    Cardinal.mk {t : Set Cover | MeasurableSet t} ≤ Cardinal.continuum := by
  have h1 : (inferInstance : MeasurableSpace Cover) =
      MeasurableSpace.generateFrom (TopologicalSpace.countableBasis Cover) := by
    rw [BorelSpace.measurable_eq (α := Cover)]
    exact (TopologicalSpace.isBasis_countableBasis Cover).borel_eq_generateFrom
  have h2 := MeasurableSpace.cardinal_measurableSet_le_continuum
    (s := TopologicalSpace.countableBasis Cover)
    ((Cardinal.le_aleph0_iff_set_countable.2
      (TopologicalSpace.countable_countableBasis Cover)).trans Cardinal.aleph0_le_continuum)
  refine le_trans (Cardinal.mk_le_of_injective (f := fun t : {t : Set Cover | MeasurableSet t} =>
    (⟨t.1, by rw [mem_setOf_eq, ← h1]; exact t.2⟩ :
      {t : Set Cover | @MeasurableSet Cover
        (MeasurableSpace.generateFrom (TopologicalSpace.countableBasis Cover)) t})) ?_) h2
  intro a b hab
  have h' := congrArg Subtype.val hab
  exact Subtype.ext h'

theorem radius_lt_half :
    (3 * (4 * Real.pi / 81) / (4 * Real.pi)) ^ ((1 : ℝ) / 3) < 1 / 2 := by
  have hp : 0 < Real.pi := Real.pi_pos
  have e : 3 * (4 * Real.pi / 81) / (4 * Real.pi) = 1 / 27 := by field_simp; ring
  rw [e]
  set r := ((1 : ℝ) / 27) ^ ((1 : ℝ) / 3)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr3 : r ^ 3 = 1 / 27 := by
    have := Real.rpow_inv_natCast_pow (x := (1 : ℝ) / 27) (n := 3) (by norm_num) (by norm_num)
    have e3 : ((3 : ℕ) : ℝ)⁻¹ = (1 : ℝ) / 3 := by norm_num
    rw [e3] at this
    exact this
  by_contra h
  rw [not_lt] at h
  nlinarith [mul_nonneg hr0 hr0]

theorem not_closure_A_reading_no_further_equality_cases :
    ¬ type_of% @ReaderA.reading_no_further_equality_cases := by
  intro H
  obtain ⟨-, -, b3, b4, -⟩ := pi_bounds
  set V := 4 * Real.pi / 81 with hV
  set r := (3 * V / (4 * Real.pi)) ^ ((1 : ℝ) / 3) with hrdef
  have hr : r < 1 / 2 := radius_lt_half
  let half : AddCircle (1 : ℝ) := ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  let P : Set (AddCircle (1 : ℝ)) → Set Cover := fun B =>
    quotientMap ⁻¹' {t : Torus | t 0 = half ∧ t 1 ∈ B}
  have hnull : volume (quotientMap ⁻¹' {t : Torus | t 0 = half}) = 0 := by
    have := (ae_torus_iff {t : Torus | t 0 = half} ∅).1 (ae_eq_empty.mpr (coordTorus_null half))
    rw [preimage_empty] at this
    exact ae_eq_empty.mp this
  have hdisj : ∀ B x, x ∈ P B → x ∉ ReaderB.ballR V := by
    intro B x hx hb
    obtain ⟨z, hz⟩ := hb
    have hx0 : ((x 0 : ℝ) : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
      have := hx.1; rwa [quotientMap_apply] at this
    obtain ⟨k, hk⟩ := (coe_eq_iff _ _).1 hx0
    have hc : |x 0 - z 0| < 1 / 2 := by
      have h1 := PiLp.norm_apply_le (x - ReaderB.lat z) 0
      rw [PiLp.sub_apply, lat_apply, Real.norm_eq_abs] at h1
      linarith
    have hm : x 0 - z 0 = 1 / 2 + ((k - z 0 : ℤ) : ℝ) := by push_cast; linarith
    rw [hm] at hc
    rcases le_or_gt 0 (k - z 0) with h | h
    · have : (0 : ℝ) ≤ ((k - z 0 : ℤ) : ℝ) := by exact_mod_cast h
      rw [abs_of_pos (by linarith)] at hc; linarith
    · have : ((k - z 0 : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (show k - z 0 ≤ -1 by omega)
      rw [abs_of_neg (by linarith)] at hc; linarith
  have hmeasP : ∀ B, MeasurableSet (P B) := by
    intro B
    have hsat : Saturated (ReaderB.ballR V ∪ P B) :=
      saturated_union (saturated_of_goodB (goodB_ballR V)) (saturated_preimage _)
    have hae : ReaderA.AEEqTorus (ReaderA.proj '' (ReaderB.ballR V ∪ P B))
        (ReaderA.torusImage (IsometryEquiv.refl _) (ReaderA.ballRegion 0 r)) := by
      unfold ReaderA.AEEqTorus
      rw [liftA_proj_image hsat, liftA_torusImage lift_refl, hrdef, liftA_ball]
      have e : (IsometryEquiv.refl Cover : Cover → Cover) ''
          (IsometryEquiv.addRight (0 : Cover) '' ReaderB.ballR V) = ReaderB.ballR V := by
        rw [image_image]; simp only [IsometryEquiv.addRight_apply, add_zero]; exact image_id _
      rw [e]
      refine union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr (measure_mono_null ?_ hnull))
      exact fun x hx => hx.1
    have hmin := ((H V b3 b4 _).2 ⟨IsometryEquiv.refl _, lift_refl, ReaderA.ballRegion 0 r,
      Or.inl ⟨b3, le_rfl, 0, rfl⟩, hae⟩)
    have hm : MeasurableSet (ReaderB.ballR V ∪ P B) := by
      have := hmin.1.1; rwa [liftA_proj_image hsat] at this
    have e : P B = (ReaderB.ballR V ∪ P B) \ ReaderB.ballR V := by
      ext x; constructor
      · intro hx; exact ⟨Or.inr hx, hdisj B x hx⟩
      · rintro ⟨hx | hx, hn⟩
        · exact absurd hx hn
        · exact hx
    rw [e]; exact hm.diff (goodB_ballR V).1
  let tpt : AddCircle (1 : ℝ) → Torus := fun s =>
    WithLp.toLp 2 (fun j : Fin 3 => if j = 0 then half else s)
  have hrec : ∀ B s, s ∈ B ↔ sec (tpt s) ∈ P B := by
    intro B s
    simp only [P, mem_preimage, q_sec, mem_setOf_eq, tpt]
    simp
  have hinj : Function.Injective (fun B : Set (AddCircle (1 : ℝ)) =>
      (⟨P B, hmeasP B⟩ : {t : Set Cover | MeasurableSet t})) := by
    intro B B' h
    have hP : P B = P B' := congrArg Subtype.val h
    ext s; rw [hrec B, hrec B', hP]
  have hcard := (Cardinal.mk_le_of_injective hinj).trans card_measurableSet_cover
  rw [Cardinal.mk_set] at hcard
  have hAC : Cardinal.mk (AddCircle (1 : ℝ)) = Cardinal.continuum := by
    rw [Cardinal.mk_congr (AddCircle.equivIco (1 : ℝ) 0), zero_add]
    exact Cardinal.mk_Ico_real (by norm_num)
  rw [hAC] at hcard
  exact absurd hcard (not_le.2 (Cardinal.cantor _))

end

end CubicClosure

#print axioms CubicClosure.closure_A_reading_classification
#print axioms CubicClosure.closure_A_reading_listed_are_minimizers
#print axioms CubicClosure.closure_A_reading_both_types_at_endpoints
#print axioms CubicClosure.no_further_of_measurable
#print axioms CubicClosure.not_closure_A_reading_no_further_equality_cases
