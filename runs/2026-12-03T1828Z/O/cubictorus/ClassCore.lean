import Closure.CubicTorusLift

/-!
# O126: the frozen classification in lift form (target O, run 2026-12-03T1828Z)

Shared bridges for the classification readings of all three readers.

* `ae_torus_iff`: two torus sets are equal `torusVolume`-a.e. iff their lifts to the cover are equal
  Lebesgue-a.e. (no measurability needed: one direction by `Measure.le_map_apply` and periodicity,
  the other through the measurable section `sec`).
* `measurePreserving_isom`: every isometry of the cover preserves Lebesgue measure (Mazur–Ulam).
* `congruentAE_iff`: the frozen `CongruentAE E F` holds iff some lift-class Euclidean isometry `g`
  carries the lift of `F` onto the lift of `E` up to a null set (with `TorusIsometryLift`).
* `minimizer_lift_iff`: the frozen theorem's equality class, for `V ∈ (0, 1/2]`, in that form.
* Lift-class isometries: composition, translations, coordinate permutations.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace CubicClosure
open OAI.CubicTorus

noncomputable section

/-! ### Periodicity and null sets -/

theorem sub_floor_mem_cube (x : Cover) :
    x - ivec (fun i => ⌊x i⌋) ∈ fundamentalCube := by
  intro i
  have h : (x - ivec (fun i => ⌊x i⌋)) i = x i - ⌊x i⌋ := by simp [ivec]
  rw [h]
  exact ⟨by linarith [Int.floor_le (x i)], by linarith [Int.lt_floor_add_one (x i)]⟩

theorem q_add_ivec (x : Cover) (n : Fin 3 → ℤ) : quotientMap (x + ivec n) = quotientMap x :=
  q_add_lattice x n

theorem null_of_cube_null {S : Set Cover} (hS : Saturated S)
    (h : volume (S ∩ fundamentalCube) = 0) : volume S = 0 := by
  have hsub : S ⊆ ⋃ n : Fin 3 → ℤ, (fun y => y + (-ivec n)) ⁻¹' (S ∩ fundamentalCube) := by
    intro x hx
    refine mem_iUnion.2 ⟨fun i => ⌊x i⌋, ?_, ?_⟩
    · refine hS x _ ?_ hx
      show quotientMap x = quotientMap (x + -ivec _)
      rw [← sub_eq_add_neg]
      have := q_add_ivec (x - ivec (fun i => ⌊x i⌋)) (fun i => ⌊x i⌋)
      rw [sub_add_cancel] at this
      exact this
    · show x + -ivec _ ∈ fundamentalCube
      rw [← sub_eq_add_neg]; exact sub_floor_mem_cube x
  refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
  rw [measure_preimage_add_right]
  exact h

theorem sec_mem_cube (t : Torus) : sec t ∈ fundamentalCube := by
  intro i
  have := (AddCircle.equivIco (1 : ℝ) 0 (t i)).2
  simp only [zero_add] at this
  exact this

theorem sec_q {x : Cover} (hx : x ∈ fundamentalCube) : sec (quotientMap x) = x := by
  ext i
  have hi : x i ∈ Ico (0 : ℝ) (0 + 1) := by rw [zero_add]; exact hx i
  simp only [sec, quotientMap_apply]
  show ((AddCircle.equivIco (1 : ℝ) 0 ((x i : ℝ) : AddCircle (1 : ℝ))) : ℝ) = x i
  rw [AddCircle.equivIco_coe_eq hi]

/-- **Torus a.e. equality is a.e. equality of lifts.** -/
theorem ae_torus_iff (E T : Set Torus) :
    E =ᵐ[torusVolume] T ↔ quotientMap ⁻¹' E =ᵐ[volume] quotientMap ⁻¹' T := by
  rw [← measure_symmDiff_eq_zero_iff, ← measure_symmDiff_eq_zero_iff, ← preimage_symmDiff]
  set N := symmDiff E T
  constructor
  · intro h
    refine null_of_cube_null (saturated_preimage N) ?_
    have h1 := Measure.le_map_apply (μ := volume.restrict fundamentalCube)
      measurable_q.aemeasurable N
    have hc : MeasurableSet fundamentalCube := by
      have : fundamentalCube = ⋂ i : Fin 3, (fun x : Cover => x i) ⁻¹' Ico 0 1 := by
        ext x; simp [fundamentalCube]
      rw [this]
      exact MeasurableSet.iInter fun i =>
        (by fun_prop : Continuous fun x : Cover => x i).measurable measurableSet_Ico
    rw [Measure.restrict_apply' hc] at h1
    unfold torusVolume at h
    rw [h] at h1
    exact nonpos_iff_eq_zero.mp h1
  · intro h
    set M := toMeasurable volume (quotientMap ⁻¹' N)
    have hM0 : volume M = 0 := by rw [measure_toMeasurable]; exact h
    have hsub : N ⊆ sec ⁻¹' M := by
      intro t ht
      exact subset_toMeasurable _ _ (show quotientMap (sec t) ∈ N by rw [q_sec]; exact ht)
    refine measure_mono_null hsub ?_
    unfold torusVolume
    rw [Measure.map_apply measurable_q (measurable_sec (measurableSet_toMeasurable _ _))]
    have hm : MeasurableSet (quotientMap ⁻¹' (sec ⁻¹' M)) :=
      measurable_q (measurable_sec (measurableSet_toMeasurable _ _))
    rw [Measure.restrict_apply hm]
    refine measure_mono_null ?_ hM0
    rintro x ⟨hx, hxc⟩
    have : sec (quotientMap x) = x := sec_q hxc
    rw [mem_preimage, mem_preimage, this] at hx
    exact hx


/-! ### Isometries of the cover -/

theorem measurePreserving_isom (g : Cover ≃ᵢ Cover) : MeasurePreserving g volume volume := by
  let g0 : Cover ≃ᵢ Cover := g.trans (IsometryEquiv.addRight (-g 0))
  have h0 : g0 0 = 0 := by simp [g0]
  let A := g0.toRealLinearIsometryEquivOfMapZero h0
  have hg : (g : Cover → Cover) = (fun y => y + g 0) ∘ A := by
    funext x
    simp [A, g0]
  rw [hg]
  exact (measurePreserving_add_right volume (g 0)).comp A.measurePreserving

theorem isom_image_eq_preimage (g : Cover ≃ᵢ Cover) (S : Set Cover) : g '' S = g.symm ⁻¹' S :=
  g.toEquiv.image_eq_preimage_symm S

theorem isom_image_ae {g : Cover ≃ᵢ Cover} {S T : Set Cover} (h : S =ᵐ[volume] T) :
    g '' S =ᵐ[volume] g '' T := by
  rw [isom_image_eq_preimage, isom_image_eq_preimage]
  exact (measurePreserving_isom g.symm).quasiMeasurePreserving.preimage_ae_eq h

/-- With `q ∘ g = φ ∘ q`, the lift of `φ '' F` is `g ''` the lift of `F`. -/
theorem preimage_image_of_comm (φ : Torus ≃ᵢ Torus) (g : Cover ≃ᵢ Cover)
    (hc : ∀ x, quotientMap (g x) = φ (quotientMap x)) (F : Set Torus) :
    quotientMap ⁻¹' (φ '' F) = g '' (quotientMap ⁻¹' F) := by
  ext x
  rw [isom_image_eq_preimage, mem_preimage, mem_preimage, mem_preimage]
  have : quotientMap (g.symm x) = φ.symm (quotientMap x) := by
    apply φ.injective
    rw [← hc, g.apply_symm_apply, φ.apply_symm_apply]
  rw [this]
  exact ⟨fun ⟨y, hy, h⟩ => by rw [← h, φ.symm_apply_apply]; exact hy,
    fun h => ⟨_, h, φ.apply_symm_apply _⟩⟩

/-- **The frozen congruence in lift form.** -/
theorem congruentAE_iff (E F : Set Torus) :
    CongruentAE E F ↔ ∃ g : Cover ≃ᵢ Cover, ReaderA.IsTorusIsometryLift g ∧
      quotientMap ⁻¹' E =ᵐ[volume] g '' (quotientMap ⁻¹' F) := by
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨g, hg, hc⟩ := torusIsometryLift_lift φ
    refine ⟨g, hg, ?_⟩
    rw [← preimage_image_of_comm φ g hc]
    exact (ae_torus_iff _ _).1 hφ
  · rintro ⟨g, hg, h⟩
    obtain ⟨φ, hc⟩ := torusIsometryLift_descent g hg
    refine ⟨φ, (ae_torus_iff _ _).2 ?_⟩
    rw [preimage_image_of_comm φ g hc]
    exact h

/-! ### Lift-class isometries -/

theorem lift_trans {g h : Cover ≃ᵢ Cover} (hg : ReaderA.IsTorusIsometryLift g)
    (hh : ReaderA.IsTorusIsometryLift h) : ReaderA.IsTorusIsometryLift (g.trans h) := by
  intro x n hn
  have hcl : ∀ (k : Cover ≃ᵢ Cover), ReaderA.IsTorusIsometryLift k → ∀ y z,
      y - z ∈ ReaderA.lattice → k y - k z ∈ ReaderA.lattice := by
    intro k hk y z hyz
    have := (hk z (y - z) hyz).1
    rwa [add_sub_cancel] at this
  have hcl' : ∀ (k : Cover ≃ᵢ Cover), ReaderA.IsTorusIsometryLift k → ∀ y z,
      y - z ∈ ReaderA.lattice → k.symm y - k.symm z ∈ ReaderA.lattice := by
    intro k hk y z hyz
    have := (hk z (y - z) hyz).2
    rwa [add_sub_cancel] at this
  have hxn : x + n - x ∈ ReaderA.lattice := by rwa [add_sub_cancel_left]
  refine ⟨?_, ?_⟩
  · exact hcl h hh _ _ (hcl g hg _ _ hxn)
  · show g.symm (h.symm (x + n)) - g.symm (h.symm x) ∈ ReaderA.lattice
    exact hcl' g hg _ _ (hcl' h hh _ _ hxn)

theorem lift_symm' {g : Cover ≃ᵢ Cover} (hg : ReaderA.IsTorusIsometryLift g) :
    ReaderA.IsTorusIsometryLift g.symm := symm_lift g hg

theorem lift_refl : ReaderA.IsTorusIsometryLift (IsometryEquiv.refl Cover) := by
  intro x n hn
  refine ⟨?_, ?_⟩ <;>
  · show x + n - x ∈ ReaderA.lattice
    rwa [add_sub_cancel_left]

/-- Translations are in the lift class. -/
theorem lift_addRight (a : Cover) : ReaderA.IsTorusIsometryLift (IsometryEquiv.addRight a) := by
  intro x n hn
  refine ⟨?_, ?_⟩
  · have : (IsometryEquiv.addRight a) (x + n) - (IsometryEquiv.addRight a) x = n := by
      simp [add_sub_add_right_eq_sub]
    rw [this]; exact hn
  · have : (IsometryEquiv.addRight a).symm (x + n) - (IsometryEquiv.addRight a).symm x = n := by
      simp
    rw [this]; exact hn

/-- Coordinate permutations of the cover. -/
def permIso (σ : Equiv.Perm (Fin 3)) : Cover ≃ᵢ Cover :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).toIsometryEquiv

theorem permIso_apply (σ : Equiv.Perm (Fin 3)) (x : Cover) (i : Fin 3) :
    permIso σ x i = x (σ.symm i) := by
  simp [permIso, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

theorem permIso_symm_apply (σ : Equiv.Perm (Fin 3)) (x : Cover) (i : Fin 3) :
    (permIso σ).symm x i = x (σ i) := by
  have h := congrArg (fun z : Cover => z (σ i)) ((permIso σ).apply_symm_apply x)
  simp only [permIso_apply, Equiv.symm_apply_apply] at h
  exact h

theorem lift_permIso (σ : Equiv.Perm (Fin 3)) : ReaderA.IsTorusIsometryLift (permIso σ) := by
  intro x n hn
  refine ⟨fun i => ?_, fun i => ?_⟩
  · obtain ⟨m, hm⟩ := hn (σ.symm i)
    refine ⟨m, ?_⟩
    have : (permIso σ (x + n) - permIso σ x) i = n (σ.symm i) := by
      rw [PiLp.sub_apply, permIso_apply, permIso_apply, PiLp.add_apply]; ring
    rw [this, hm]
  · obtain ⟨m, hm⟩ := hn (σ i)
    refine ⟨m, ?_⟩
    have : ((permIso σ).symm (x + n) - (permIso σ).symm x) i = n (σ i) := by
      rw [PiLp.sub_apply, permIso_symm_apply, permIso_symm_apply, PiLp.add_apply]; ring
    rw [this, hm]

theorem saturated_isom_image {g : Cover ≃ᵢ Cover} (hg : ReaderA.IsTorusIsometryLift g)
    {L : Set Cover} (hL : Saturated L) : Saturated (g '' L) := by
  intro x y hxy hx
  rw [isom_image_eq_preimage] at hx ⊢
  rw [mem_preimage] at hx ⊢
  refine hL _ _ ?_ hx
  rw [quotientMap_eq_iff] at hxy ⊢
  have := (hg y (x - y) hxy).2
  rwa [add_sub_cancel] at this

/-! ### The frozen classification in lift form -/

/-- The frozen theorem's equality class at `V ∈ (0, 1/2]`, every congruence written by a lift-class
Euclidean isometry and Lebesgue-a.e. equality of lifts. -/
theorem minimizer_lift_iff {V : ℝ} (hV0 : 0 < V) (hV1 : V ≤ 1 / 2) (E : Set Torus) :
    IsMinimizerAt V E ↔
      (V ≤ 4 * Real.pi / 81 ∧ ∃ g : Cover ≃ᵢ Cover, ReaderA.IsTorusIsometryLift g ∧
        quotientMap ⁻¹' E =ᵐ[volume] g '' (quotientMap ⁻¹' canonicalBall V)) ∨
      (4 * Real.pi / 81 ≤ V ∧ V ≤ 1 / Real.pi ∧ ∃ g : Cover ≃ᵢ Cover,
        ReaderA.IsTorusIsometryLift g ∧
        quotientMap ⁻¹' E =ᵐ[volume] g '' (quotientMap ⁻¹' canonicalTube V)) ∨
      (1 / Real.pi ≤ V ∧ ∃ g : Cover ≃ᵢ Cover, ReaderA.IsTorusIsometryLift g ∧
        quotientMap ⁻¹' E =ᵐ[volume] g '' (quotientMap ⁻¹' canonicalSlab V)) := by
  have hV : V ∈ Ioo (0 : ℝ) 1 := ⟨hV0, by linarith⟩
  rw [(unit_cubic_isoperimetric V hV).2.2, StandardRegionAt, if_pos hV1, SmallStandardRegion,
    congruentAE_iff, congruentAE_iff, congruentAE_iff]


/-! ### Consequences: congruence invariance and the canonical regions -/

theorem minimizer_of_congr {V : ℝ} (hV0 : 0 < V) (hV1 : V ≤ 1 / 2) {E F : Set Torus}
    {g : Cover ≃ᵢ Cover} (hg : ReaderA.IsTorusIsometryLift g)
    (hEF : quotientMap ⁻¹' E =ᵐ[volume] g '' (quotientMap ⁻¹' F)) (hF : IsMinimizerAt V F) :
    IsMinimizerAt V E := by
  rw [minimizer_lift_iff hV0 hV1] at hF ⊢
  have key : ∀ K : Set Cover, (∃ h : Cover ≃ᵢ Cover, ReaderA.IsTorusIsometryLift h ∧
      quotientMap ⁻¹' F =ᵐ[volume] h '' K) → ∃ h : Cover ≃ᵢ Cover,
      ReaderA.IsTorusIsometryLift h ∧ quotientMap ⁻¹' E =ᵐ[volume] h '' K := by
    rintro K ⟨h, hh, hFK⟩
    refine ⟨h.trans g, lift_trans hh hg, hEF.trans ?_⟩
    have := isom_image_ae (g := g) hFK
    rw [image_image] at this
    exact this
  rcases hF with ⟨a, hb⟩ | ⟨a, b, hb⟩ | ⟨a, hb⟩
  · exact Or.inl ⟨a, key _ hb⟩
  · exact Or.inr (Or.inl ⟨a, b, key _ hb⟩)
  · exact Or.inr (Or.inr ⟨a, key _ hb⟩)

/-! ### Reader B's regions are the canonical lifts -/

theorem lv_sub (w z : Fin 3 → ℤ) : latticeVector (w - z) = latticeVector w - latticeVector z := by
  ext i; simp [latticeVector]

theorem lv_apply (z : Fin 3 → ℤ) (i : Fin 3) : latticeVector z i = z i := by
  simp [latticeVector]

theorem ballR_per (V : ℝ) (z : Fin 3 → ℤ) (x : Cover) :
    x + latticeVector z ∈ ReaderB.ballR V ↔ x ∈ ReaderB.ballR V := by
  simp only [ReaderB.ballR, mem_setOf_eq, lat_eq]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w - z, ?_⟩
    rw [lv_sub]; convert hw using 2; abel
  · rintro ⟨w, hw⟩
    refine ⟨w + z, ?_⟩
    have : latticeVector (w + z) = latticeVector w + latticeVector z := by
      ext i; simp [latticeVector]
    rw [this]; convert hw using 2; abel

theorem tubeR_per (V : ℝ) (z : Fin 3 → ℤ) (x : Cover) :
    x + latticeVector z ∈ ReaderB.tubeR V ↔ x ∈ ReaderB.tubeR V := by
  simp only [ReaderB.tubeR, mem_setOf_eq, PiLp.add_apply, lv_apply]
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨a - z 0, b - z 1, ?_⟩
    push_cast; convert h using 3 <;> ring
  · rintro ⟨a, b, h⟩
    refine ⟨a + z 0, b + z 1, ?_⟩
    push_cast; convert h using 3 <;> ring

theorem slabR_per (V : ℝ) (z : Fin 3 → ℤ) (x : Cover) :
    x + latticeVector z ∈ ReaderB.slabR V ↔ x ∈ ReaderB.slabR V := by
  simp only [ReaderB.slabR, mem_setOf_eq, PiLp.add_apply, lv_apply, Int.fract_add_intCast]

theorem goodB_ballR (V : ℝ) : GoodB (ReaderB.ballR V) := by
  refine ⟨?_, (isPer_ind_iff _).2 (ballR_per V)⟩
  have : ReaderB.ballR V = ⋃ z : Fin 3 → ℤ,
      Metric.ball (ReaderB.lat z) ((3 * V / (4 * Real.pi)) ^ ((1 : ℝ) / 3)) := by
    ext x; simp [ReaderB.ballR, dist_eq_norm]
  rw [this]
  exact MeasurableSet.iUnion fun z => measurableSet_ball

theorem goodB_tubeR (V : ℝ) : GoodB (ReaderB.tubeR V) := by
  refine ⟨?_, (isPer_ind_iff _).2 (tubeR_per V)⟩
  have : ReaderB.tubeR V = ⋃ a : ℤ, ⋃ b : ℤ,
      {x : Cover | (x 0 - a) ^ 2 + (x 1 - b) ^ 2 < Real.sqrt (V / Real.pi) ^ 2} := by
    ext x; simp [ReaderB.tubeR]
  rw [this]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => ?_
  exact measurableSet_lt (by fun_prop) measurable_const

theorem goodB_slabR (V : ℝ) : GoodB (ReaderB.slabR V) := by
  refine ⟨?_, (isPer_ind_iff _).2 (slabR_per V)⟩
  exact measurableSet_lt (measurable_fract.comp (by fun_prop)) measurable_const

theorem lift_canonicalBall (V : ℝ) : quotientMap ⁻¹' canonicalBall V = ReaderB.ballR V := by
  rw [← region_ball, preimage_image_q (saturated_of_goodB (goodB_ballR V))]

/-- The rotation of coordinates carrying the third axis to the first. -/
def rot : Cover ≃ᵢ Cover := permIso (finRotate 3)

theorem lift_rot : ReaderA.IsTorusIsometryLift rot := lift_permIso _

theorem lift_canonicalTube (V : ℝ) :
    quotientMap ⁻¹' canonicalTube V = rot '' ReaderB.tubeR V := by
  rw [isom_image_eq_preimage, ← preimage_image_q (saturated_of_goodB (goodB_tubeR V)),
    region_tube]
  ext x
  simp only [mem_preimage, mem_setOf_eq, canonicalTube, quotientMap_apply, rot]
  rw [permIso_symm_apply, permIso_symm_apply]
  rfl

/-- The translation carrying reader B's slab onto the centred frozen slab. -/
def slabIso (V : ℝ) : Cover ≃ᵢ Cover := IsometryEquiv.addRight (-slabShift V)

theorem lift_slabIso (V : ℝ) : ReaderA.IsTorusIsometryLift (slabIso V) := lift_addRight _

theorem lift_canonicalSlab {V : ℝ} (hV : 0 < V) (hV2 : V ≤ 1 / 2) :
    quotientMap ⁻¹' canonicalSlab V =ᵐ[volume] slabIso V '' ReaderB.slabR V := by
  have hsat : Saturated (slabIso V '' ReaderB.slabR V) :=
    saturated_isom_image (lift_slabIso V) (saturated_of_goodB (goodB_slabR V))
  have h := (ae_torus_iff _ _).1 (region_slab_ae V hV hV2)
  have himg : (fun x => x - WithLp.toLp 2 (Pi.single 0 (V / 2))) '' ReaderB.slabR V =
      slabIso V '' ReaderB.slabR V := by
    ext x; simp [slabIso, slabShift, sub_eq_add_neg]
  rw [himg, preimage_image_q hsat] at h
  exact h.symm

/-- **The frozen equality class, written with reader B's three regions.** -/
theorem minimizer_B_iff {V : ℝ} (hV0 : 0 < V) (hV1 : V ≤ 1 / 2) (E : Set Torus) :
    IsMinimizerAt V E ↔
      (V ≤ 4 * Real.pi / 81 ∧ ∃ g : Cover ≃ᵢ Cover, ReaderA.IsTorusIsometryLift g ∧
        quotientMap ⁻¹' E =ᵐ[volume] g '' ReaderB.ballR V) ∨
      (4 * Real.pi / 81 ≤ V ∧ V ≤ 1 / Real.pi ∧ ∃ g : Cover ≃ᵢ Cover,
        ReaderA.IsTorusIsometryLift g ∧ quotientMap ⁻¹' E =ᵐ[volume] g '' ReaderB.tubeR V) ∨
      (1 / Real.pi ≤ V ∧ ∃ g : Cover ≃ᵢ Cover, ReaderA.IsTorusIsometryLift g ∧
        quotientMap ⁻¹' E =ᵐ[volume] g '' ReaderB.slabR V) := by
  rw [minimizer_lift_iff hV0 hV1, lift_canonicalBall, lift_canonicalTube]
  have hcomp : ∀ (k : Cover ≃ᵢ Cover) (K : Set Cover) (g : Cover ≃ᵢ Cover),
      g '' (k '' K) = (k.trans g) '' K := by
    intro k K g; rw [image_image]; rfl
  have hslab : ∀ g : Cover ≃ᵢ Cover, g '' (quotientMap ⁻¹' canonicalSlab V) =ᵐ[volume]
      (slabIso V).trans g '' ReaderB.slabR V := by
    intro g; rw [← hcomp]; exact isom_image_ae (lift_canonicalSlab hV0 hV1)
  have hslab' : ∀ g : Cover ≃ᵢ Cover, g '' ReaderB.slabR V =ᵐ[volume]
      ((slabIso V).symm.trans g) '' (quotientMap ⁻¹' canonicalSlab V) := by
    intro g
    rw [← hcomp]
    have h1 := isom_image_ae (g := (slabIso V).symm) (lift_canonicalSlab hV0 hV1)
    have h2 : (slabIso V).symm '' (slabIso V '' ReaderB.slabR V) = ReaderB.slabR V := by
      rw [image_image]; simp
    rw [h2] at h1
    exact isom_image_ae h1.symm
  refine or_congr ?_ (or_congr ?_ ?_)
  · rfl
  · refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩)
    · rintro ⟨g, hg, h⟩
      exact ⟨rot.trans g, lift_trans lift_rot hg, by rw [← hcomp]; exact h⟩
    · rintro ⟨g, hg, h⟩
      refine ⟨rot.symm.trans g, lift_trans (lift_symm' lift_rot) hg, ?_⟩
      have : (rot.symm.trans g) '' (rot '' ReaderB.tubeR V) = g '' ReaderB.tubeR V := by
        rw [image_image]; congr 1; funext x; simp
      rw [this]; exact h
  · refine and_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨g, hg, h⟩
      exact ⟨(slabIso V).trans g, lift_trans (lift_slabIso V) hg, h.trans (hslab g)⟩
    · rintro ⟨g, hg, h⟩
      exact ⟨(slabIso V).symm.trans g, lift_trans (lift_symm' (lift_slabIso V)) hg,
        h.trans (hslab' g)⟩

end

end CubicClosure

#print axioms CubicClosure.ae_torus_iff
#print axioms CubicClosure.congruentAE_iff
#print axioms CubicClosure.minimizer_B_iff
#print axioms CubicClosure.minimizer_of_congr
