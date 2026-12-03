import Closure.VlasovTransport

/-!
# O142 (`vlasov`): positivity propagation, the named bridges `NonnegA` and `NonnegB`

Run 2026-12-03T2028Z (auditor run under 48.4). Proves the two named Props left open by runs 0828Z and 1428Z:
a classical solution of reader A's (resp. reader B's) relativistic Vlasov–Maxwell system with nonnegative
initial density stays nonnegative for `t ≥ 0`.

Is the Prop true as stated (working note of run 1628Z)? The solution classes ask only `C¹` of `f, E, B` on the
time slabs and compact `(x, v)`-support on every finite horizon; no global bound on the fields. Positivity still
holds, by a backward-characteristic argument that never needs global characteristics:

* Suppose `f (t₁, z) = c < 0`. Along a backward characteristic `ż = Φ (t, z)`,
  `Φ (t, x, v) = (u v, E (t, x) + u v × B (t, x))`, the Vlasov equation says `d/dt f (t, z t) = 0`, so `f = c ≠ 0`
  along it, hence the curve stays in the compact support set `K` of the horizon `[0, t₁]`.
* On `[0, t₁] × closedBall 0 (R + 1)` (`K ⊆ closedBall 0 R`) the field is bounded by `M` and Lipschitz in `z`
  (it is `C¹` on `{t ≥ 0}`), so Picard–Lindelöf gives a solution on a backward step of the fixed length
  `δ = 1 / (M + 1)` from any point of `K` (`step`).
* Finitely many steps reach `t = 0` (`descend`), where `f (0, w) = f₀ w ≥ 0`, contradicting `c < 0`.

Generic part: `core` (any proper real normed space `Z`, any `C¹` field `Φ`, any `g` satisfying the transport
equation `g' p (1, Φ p) = 0` within a set containing the horizon slab). Reader-specific parts: the field is `C¹`
(`fieldA_C1`, `fieldB_C1`), and each reader's Vlasov equation is the transport equation of `core`.
-/

open scoped ContDiff Topology NNReal
open MeasureTheory Filter Set Metric

namespace VlasovNonneg

open VlasovTransport

/-! ## Generic: a `C¹` field on `{t ≥ 0}` is bounded and uniformly Lipschitz on compact pieces -/

section Field

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem field_bounds [ProperSpace Z] {Φ : ℝ × Z → Z} (hΦ : ContDiffOn ℝ 1 Φ (Hs Z)) (t₁ ρ : ℝ) :
    ∃ L M : ℝ≥0, (∀ r ∈ Icc 0 t₁, LipschitzOnWith L (fun z => Φ (r, z)) (closedBall 0 ρ)) ∧
      (∀ r ∈ Icc 0 t₁, ∀ z ∈ closedBall (0 : Z) ρ, ‖Φ (r, z)‖ ≤ M) := by
  have hU : UniqueDiffOn ℝ (Hs Z) := uniqueDiffOn_half
  have hcpt : IsCompact (Icc 0 t₁ ×ˢ closedBall (0 : Z) ρ) :=
    isCompact_Icc.prod (isCompact_closedBall 0 ρ)
  have hsub : Icc 0 t₁ ×ˢ closedBall (0 : Z) ρ ⊆ Hs Z := fun p hp => (hp.1.1 : (0 : ℝ) ≤ p.1)
  have hDc : ContinuousOn (fderivWithin ℝ Φ (Hs Z)) (Hs Z) := hΦ.continuousOn_fderivWithin hU le_rfl
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn (hDc.mono hsub)
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn (hΦ.continuousOn.mono hsub)
  refine ⟨C.toNNReal, M.toNNReal, fun r hr => ?_,
    fun r hr z hz => by rw [Real.coe_toNNReal']; exact (hM (r, z) ⟨hr, hz⟩).trans (le_max_left _ _)⟩
  have hd : ∀ z ∈ closedBall (0 : Z) ρ, HasFDerivWithinAt (fun z => Φ (r, z))
      ((fderivWithin ℝ Φ (Hs Z) (r, id z)).comp ((0 : Z →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Z)))
      (closedBall 0 ρ) z := fun z _ =>
    (space_hasFDeriv hΦ hr.1 (c := id) (hasFDerivAt_id z)).hasFDerivWithinAt
  refine (convex_closedBall (0 : Z) ρ).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le hd
    (fun z hz => ?_)
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 : ‖(0 : Z →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Z)‖ ≤ 1 := by
    rw [ContinuousLinearMap.opNorm_prod]
    simpa using ContinuousLinearMap.norm_id_le
  calc ‖fderivWithin ℝ Φ (Hs Z) (r, id z)‖ * ‖(0 : Z →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Z)‖
      ≤ max C 0 * 1 := by
        apply mul_le_mul ((hC (r, z) ⟨hr, hz⟩).trans (le_max_left _ _)) h1 (norm_nonneg _)
          (le_max_right _ _)
    _ = max C 0 := mul_one _

theorem field_contTime {Φ : ℝ × Z → Z} (hΦ : ContDiffOn ℝ 1 Φ (Hs Z)) (t₁ : ℝ) (z : Z) :
    ContinuousOn (fun r => Φ (r, z)) (Icc 0 t₁) :=
  hΦ.continuousOn.comp (by fun_prop) (fun r hr => (hr.1 : (0 : ℝ) ≤ (r, z).1))

end Field

/-! ## Generic: one backward step, then descent to `t = 0` -/

section Core

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- One backward step of length `min δ s` along the characteristic through a point where `g = c`. -/
theorem step {g : ℝ × Z → ℝ} {g' : ℝ × Z → (ℝ × Z →L[ℝ] ℝ)} {S : Set (ℝ × Z)} {Φ : ℝ × Z → Z}
    {t₁ ρ : ℝ} {L M : ℝ≥0}
    (hS : ∀ p : ℝ × Z, p.1 ∈ Icc 0 t₁ → p ∈ S)
    (hg : ∀ p : ℝ × Z, p.1 ∈ Icc 0 t₁ → HasFDerivWithinAt g (g' p) S p)
    (htr : ∀ p : ℝ × Z, p.1 ∈ Icc 0 t₁ → g' p (1, Φ p) = 0)
    (hL : ∀ r ∈ Icc 0 t₁, LipschitzOnWith L (fun z => Φ (r, z)) (closedBall 0 (ρ + 1)))
    (hM : ∀ r ∈ Icc 0 t₁, ∀ z ∈ closedBall (0 : Z) (ρ + 1), ‖Φ (r, z)‖ ≤ M)
    (hct : ∀ z, ContinuousOn (fun r => Φ (r, z)) (Icc 0 t₁))
    {c : ℝ} {s : ℝ} (hs : s ∈ Ioc 0 t₁) {z : Z} (hz : z ∈ closedBall (0 : Z) ρ)
    (hgz : g (s, z) = c) :
    ∃ w, g (max (s - 1 / ((M : ℝ) + 1)) 0, w) = c := by
  set δ : ℝ := 1 / ((M : ℝ) + 1) with hδ
  have hM0 : (0 : ℝ) ≤ M := M.2
  have hδpos : 0 < δ := by rw [hδ]; positivity
  set tmin : ℝ := max (s - δ) 0 with htmin
  have htmin_lt : tmin < s := max_lt (by linarith) hs.1
  have htmin0 : 0 ≤ tmin := le_max_right _ _
  have hIcc : ∀ t ∈ Icc tmin s, t ∈ Icc 0 t₁ := fun t ht => ⟨htmin0.trans ht.1, ht.2.trans hs.2⟩
  let t₀ : Icc tmin s := ⟨s, htmin_lt.le, le_rfl⟩
  have hball : closedBall z 1 ⊆ closedBall (0 : Z) (ρ + 1) := by
    intro y hy
    rw [mem_closedBall, dist_zero_right] at hz ⊢
    rw [mem_closedBall, dist_eq_norm] at hy
    calc ‖y‖ = ‖(y - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ ρ + 1 := by linarith
  have hPL : IsPicardLindelof (fun t x => Φ (t, x)) t₀ z 1 0 M L := by
    refine ⟨fun t ht => (hL t (hIcc t ht)).mono hball, fun x _ => (hct x).mono (fun t ht => hIcc t ht),
      fun t ht x hx => hM t (hIcc t ht) x (hball hx), ?_⟩
    have h1 : max (s - s) (s - tmin) ≤ δ := by
      rw [sub_self]
      exact max_le hδpos.le (by rw [htmin]; linarith [le_max_left (s - δ) 0])
    have h2 : (M : ℝ) * δ ≤ 1 := by
      rw [hδ, mul_one_div, div_le_one (by positivity)]; linarith
    simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero]
    calc (M : ℝ) * max ((t₀ : ℝ) - (t₀ : ℝ)) ((t₀ : ℝ) - tmin)
        = (M : ℝ) * max (s - s) (s - tmin) := rfl
      _ ≤ (M : ℝ) * δ := mul_le_mul_of_nonneg_left h1 hM0
      _ ≤ 1 := h2
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨α tmin, ?_⟩
  have hderiv : ∀ t ∈ Icc tmin s, HasDerivWithinAt (fun t => g (t, α t)) 0 (Icc tmin s) t := by
    intro t ht
    have hcurve : HasDerivWithinAt (fun t => (t, α t)) ((1 : ℝ), Φ (t, α t)) (Icc tmin s) t :=
      (hasDerivWithinAt_id t _).prodMk (hα t ht)
    have hcomp := (hg (t, α t) (hIcc t ht)).comp_hasDerivWithinAt t hcurve
      (fun t' ht' => hS (t', α t') (hIcc t' ht'))
    rw [htr (t, α t) (hIcc t ht)] at hcomp
    exact hcomp
  have hconst := constant_of_derivWithin_zero
    (fun t ht => (hderiv t ht).differentiableWithinAt)
    (fun t ht => (hderiv t (Ico_subset_Icc_self ht)).derivWithin
      (uniqueDiffOn_Icc htmin_lt t (Ico_subset_Icc_self ht)))
  have := hconst s ⟨htmin_lt.le, le_rfl⟩
  have hα0' : α s = z := hα0
  simp only [hα0'] at this
  rw [← hgz, this]

/-- **Core.** If `g` satisfies the transport equation along a `C¹` field and `g ≠ 0` only on a compact set on the
horizon `[0, t₁]`, every nonzero value of `g` at time `t₁` is taken at time `0`. -/
theorem core [ProperSpace Z] {g : ℝ × Z → ℝ} {g' : ℝ × Z → (ℝ × Z →L[ℝ] ℝ)} {S : Set (ℝ × Z)}
    {Φ : ℝ × Z → Z} {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (hS : ∀ p : ℝ × Z, p.1 ∈ Icc 0 t₁ → p ∈ S)
    (hg : ∀ p : ℝ × Z, p.1 ∈ Icc 0 t₁ → HasFDerivWithinAt g (g' p) S p)
    (htr : ∀ p : ℝ × Z, p.1 ∈ Icc 0 t₁ → g' p (1, Φ p) = 0)
    (hΦ : ContDiffOn ℝ 1 Φ (Hs Z))
    {K : Set Z} (hK : IsCompact K) (hsupp : ∀ r ∈ Icc 0 t₁, ∀ z, g (r, z) ≠ 0 → z ∈ K)
    {c : ℝ} (hc : c ≠ 0) {z : Z} (hz : g (t₁, z) = c) : ∃ w, g (0, w) = c := by
  obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_closedBall (0 : Z)
  obtain ⟨L, M, hL, hM⟩ := field_bounds hΦ t₁ (ρ + 1)
  set δ : ℝ := 1 / ((M : ℝ) + 1) with hδ
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have key : ∀ n : ℕ, ∃ w, g (max (t₁ - n * δ) 0, w) = c := by
    intro n
    induction n with
    | zero => exact ⟨z, by simpa [max_eq_left ht₁] using hz⟩
    | succ n ih =>
      obtain ⟨w, hw⟩ := ih
      by_cases hpos : 0 < t₁ - n * δ
      · have hs : t₁ - n * δ ∈ Ioc 0 t₁ := ⟨hpos, by
          have : (0 : ℝ) ≤ n * δ := by positivity
          linarith⟩
        rw [max_eq_left hpos.le] at hw
        have hwK : w ∈ closedBall (0 : Z) ρ := hρ (hsupp _ ⟨hpos.le, hs.2⟩ w (by rw [hw]; exact hc))
        obtain ⟨w', hw'⟩ := step hS hg htr hL hM (field_contTime hΦ t₁) hs hwK hw
        refine ⟨w', ?_⟩
        rw [← hw']
        congr 3
        push_cast
        ring
      · push Not at hpos
        refine ⟨w, ?_⟩
        rw [max_eq_right hpos] at hw
        rw [max_eq_right (by push_cast; nlinarith)]
        exact hw
  obtain ⟨n, hn⟩ := exists_nat_ge (t₁ / δ)
  obtain ⟨w, hw⟩ := key n
  refine ⟨w, ?_⟩
  rw [max_eq_right] at hw
  · exact hw
  · rw [div_le_iff₀ hδpos] at hn; linarith

end Core

/-! ## The Vlasov field is `C¹` on `{t ≥ 0}` (generic in the velocity map and the cross product) -/

section FieldC1

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The characteristic field `Φ (t, x, v) = (U v, E (t, x) + X (U v) (B (t, x)))`. -/
def charField (U : Y → Y) (X : Y → Y → Y) (E B : ℝ × Y → Y) (p : ℝ × (Y × Y)) : Y × Y :=
  (U p.2.2, E (p.1, p.2.1) + X (U p.2.2) (B (p.1, p.2.1)))

theorem charField_C1 {U : Y → Y} {X : Y → Y → Y} (hU : ContDiff ℝ 1 U)
    (hX : ContDiff ℝ 1 (fun q : Y × Y => X q.1 q.2)) {E B : ℝ × Y → Y}
    (hE : ContDiffOn ℝ 1 E (Hs Y)) (hB : ContDiffOn ℝ 1 B (Hs Y)) :
    ContDiffOn ℝ 1 (charField U X E B) (Hs (Y × Y)) := by
  have hπ : ContDiff ℝ 1 (fun p : ℝ × (Y × Y) => (p.1, p.2.1)) := by fun_prop
  have hmaps : MapsTo (fun p : ℝ × (Y × Y) => (p.1, p.2.1)) (Hs (Y × Y)) (Hs Y) := fun p hp => hp
  have hE' : ContDiffOn ℝ 1 (fun p : ℝ × (Y × Y) => E (p.1, p.2.1)) (Hs (Y × Y)) :=
    hE.comp hπ.contDiffOn hmaps
  have hB' : ContDiffOn ℝ 1 (fun p : ℝ × (Y × Y) => B (p.1, p.2.1)) (Hs (Y × Y)) :=
    hB.comp hπ.contDiffOn hmaps
  have hUv : ContDiff ℝ 1 (fun p : ℝ × (Y × Y) => U p.2.2) := hU.comp (by fun_prop)
  have hXc : ContDiffOn ℝ 1 (fun p : ℝ × (Y × Y) => X (U p.2.2) (B (p.1, p.2.1))) (Hs (Y × Y)) :=
    hX.comp_contDiffOn (hUv.contDiffOn.prodMk hB')
  exact hUv.contDiffOn.prodMk (hE'.add hXc)

end FieldC1

/-! ## Reader A (`V3 = Fin 3 → ℝ`, slabs `[0, T)`) -/

section ReaderA

open ReaderA.Vlasov

theorem uA_contDiff : ContDiff ℝ 1 (ReaderA.Vlasov.u) := by
  have hd : ContDiff ℝ 1 (fun v : V3 => 1 + ReaderA.Vlasov.dot v v) := by
    unfold ReaderA.Vlasov.dot; fun_prop
  have hpos : ∀ v : V3, 0 < 1 + ReaderA.Vlasov.dot v v := fun v => by
    have : 0 ≤ ReaderA.Vlasov.dot v v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    linarith
  have hq : ContDiff ℝ 1 (fun v : V3 => ReaderA.Vlasov.q v) :=
    hd.sqrt fun v => (hpos v).ne'
  have hq0 : ∀ v : V3, ReaderA.Vlasov.q v ≠ 0 := fun v => (Real.sqrt_pos.2 (hpos v)).ne'
  exact (hq.inv hq0).smul contDiff_id

theorem crossA_contDiff : ContDiff ℝ 1 (fun q : V3 × V3 => ReaderA.Vlasov.cross q.1 q.2) := by
  unfold ReaderA.Vlasov.cross
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp [cross_apply] <;> fun_prop

/-- **`NonnegA` proved**: reader A's global classical solutions stay nonnegative. -/
theorem nonnegA : VlasovClosure.NonnegA := by
  intro f0 E0 B0 f E B hd hsol t ht x v
  by_contra hneg
  push Not at hneg
  have hT : (0 : ℝ) < t + 1 := by linarith
  have hs := hsol (t + 1) hT
  have hE : ContDiffOn ℝ 1 E (Hs V3) := c1_of_slabs fun T hT => (hsol T hT).E_C1
  have hB : ContDiffOn ℝ 1 B (Hs V3) := c1_of_slabs fun T hT => (hsol T hT).B_C1
  obtain ⟨K, hK, hKs⟩ := hs.supp_compact t (by linarith)
  have hslab : ∀ p : ℝ × (V3 × V3), p.1 ∈ Icc 0 t → p ∈ slabF (t + 1) :=
    fun p hp => ⟨⟨hp.1, by linarith [hp.2]⟩, trivial⟩
  have hdiff : DifferentiableOn ℝ f (slabF (t + 1)) := by
    first
    | exact hs.f_C1.differentiableOn one_ne_zero; done
    | exact hs.f_C1.differentiableOn le_rfl; done
  have htr : ∀ p : ℝ × (V3 × V3), p.1 ∈ Icc 0 t →
      fderivWithin ℝ f (slabF (t + 1)) p (1, charField u cross E B p) = 0 := by
    rintro ⟨r, y, w⟩ hp
    have hv := hs.vlasov r ⟨hp.1, by linarith [hp.2]⟩ y w
    simp only [dtF, dxF, dvF] at hv
    rw [← map_add, ← map_add] at hv
    convert hv using 2
    simp [charField]
  obtain ⟨⟨w1, w2⟩, hw⟩ := core (g := f) (g' := fderivWithin ℝ f (slabF (t + 1))) ht hslab
    (fun p hp => (hdiff p (hslab p hp)).hasFDerivWithinAt) htr
    (charField_C1 uA_contDiff crossA_contDiff hE hB) hK
    (fun r hr z hz => hKs r hr z.1 z.2 hz) hneg.ne (z := (x, v)) rfl
  have h0 := hs.init_f w1 w2
  have h1 := hd.f0_nonneg (w1, w2)
  have : f (0, w1, w2) = f (t, x, v) := hw
  linarith

end ReaderA

/-! ## Reader B (`EuclideanSpace ℝ (Fin 3)`, curried functions, `I = Ici 0`) -/

section ReaderB

open ReaderB.Vlasov

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem uB_contDiff : ContDiff ℝ 1 (ReaderB.Vlasov.u) := by
  have hd : ContDiff ℝ 1 (fun v : E3 => 1 + ‖v‖ ^ 2) := contDiff_const.add (contDiff_norm_sq ℝ)
  have hpos : ∀ v : E3, 0 < 1 + ‖v‖ ^ 2 := fun v => by positivity
  have hq : ContDiff ℝ 1 (fun v : E3 => ReaderB.Vlasov.q v) := hd.sqrt fun v => (hpos v).ne'
  have hq0 : ∀ v : E3, ReaderB.Vlasov.q v ≠ 0 := fun v => (Real.sqrt_pos.2 (hpos v)).ne'
  exact (hq.inv hq0).smul contDiff_id

theorem crossB_contDiff : ContDiff ℝ 1 (fun q : E3 × E3 => ReaderB.Vlasov.cross q.1 q.2) := by
  refine contDiff_piLp' 2 fun i => ?_
  have h : ∀ j : Fin 3, ContDiff ℝ 1 (fun q : E3 × E3 => q.1 j) := fun j =>
    (contDiff_piLp_apply 2).comp contDiff_fst
  have h' : ∀ j : Fin 3, ContDiff ℝ 1 (fun q : E3 × E3 => q.2 j) := fun j =>
    (contDiff_piLp_apply 2).comp contDiff_snd
  fin_cases i <;> simp [ReaderB.Vlasov.cross] <;>
    exact ((h _).mul (h' _)).sub ((h _).mul (h' _))

/-- **`NonnegB` proved**: reader B's global classical solutions stay nonnegative. -/
theorem nonnegB : VlasovClosure.NonnegB := by
  intro f₀ E₀ B₀ f E B hd h t ht x v
  by_contra hneg
  push Not at hneg
  set G : ℝ × (E3 × E3) → ℝ := fun p => f p.1 p.2.1 p.2.2 with hGdef
  have hHs : ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W],
      (Ici (0 : ℝ) ×ˢ (univ : Set W)) = Hs W := fun W _ _ => by
    ext p; simp [Hs]
  have hG : ContDiffOn ℝ 1 G (Hs (E3 × E3)) := by rw [← hHs]; exact h.f_C1
  have hE : ContDiffOn ℝ 1 (fun p : ℝ × E3 => E p.1 p.2) (Hs E3) := by rw [← hHs]; exact h.E_C1
  have hB : ContDiffOn ℝ 1 (fun p : ℝ × E3 => B p.1 p.2) (Hs E3) := by rw [← hHs]; exact h.B_C1
  obtain ⟨K, hK, hKs⟩ := h.supp_cpt 0 t Icc_subset_Ici_self
  have htr : ∀ p : ℝ × (E3 × E3), p.1 ∈ Icc 0 t →
      fderivWithin ℝ G (Hs (E3 × E3)) p
        (1, charField u cross (fun q => E q.1 q.2) (fun q => B q.1 q.2) p) = 0 := by
    rintro ⟨r, y, w⟩ hp
    have hv := h.vlasov r hp.1 y w
    have h1 : derivWithin (fun s => f s y w) (Ici 0) r =
        fderivWithin ℝ G (Hs (E3 × E3)) (r, y, w) (1, 0) := time_deriv hG hp.1 (y, w)
    have h2 : fderiv ℝ (fun y' => f r y' w) y (u w) =
        fderivWithin ℝ G (Hs (E3 × E3)) (r, y, w) (0, ContinuousLinearMap.inl ℝ E3 E3 (u w)) :=
      space_fderiv hG hp.1 (c := fun y' => (y', w)) (hasFDerivAt_prodMk_left y w) (u w)
    have h3 : fderiv ℝ (fun w' => f r y w') w (E r y + cross (u w) (B r y)) =
        fderivWithin ℝ G (Hs (E3 × E3)) (r, y, w)
          (0, ContinuousLinearMap.inr ℝ E3 E3 (E r y + cross (u w) (B r y))) :=
      space_fderiv hG hp.1 (c := fun w' => (y, w')) (hasFDerivAt_prodMk_right y w) _
    rw [h1, h2, h3, ← map_add, ← map_add] at hv
    convert hv using 2
    simp [charField]
  obtain ⟨⟨w1, w2⟩, hw⟩ := core (g := G) (g' := fderivWithin ℝ G (Hs (E3 × E3))) ht
    (fun p hp => (hp.1 : (0 : ℝ) ≤ p.1))
    (fun p hp => hasFD hG (p := p) hp.1) htr
    (charField_C1 uB_contDiff crossB_contDiff hE hB) hK
    (fun r hr z hz => hKs r hr z.1 z.2 hz) hneg.ne (z := (x, v)) rfl
  have h0 := h.init_f w1 w2
  have h1 := hd.f_nonneg w1 w2
  have : f 0 w1 w2 = f t x v := hw
  linarith

end ReaderB


/-! ## The readings, now closed outright -/

/-- Reader A's theorem (existence, smoothness, compact support, uniqueness among reader A's classical
solutions), closed: no named Prop left. -/
theorem closure_A_thm_global : type_of% @ReaderA.Vlasov.reading_thm_global :=
  closure_A_thm_global_of_nonneg nonnegA

/-- Reader A's abstract statement, closed. -/
theorem closure_A_abstract : type_of% @ReaderA.Vlasov.reading_abstract_vlasov :=
  closure_A_abstract_of_nonneg nonnegA

/-- Reader B's uniqueness half, closed. -/
theorem closure_B_uniqueness : type_of% @ReaderB.Vlasov.reading_thm_global_uniqueness :=
  VlasovClosure.closure_B_uniqueness_of_nonneg nonnegB

/-- Reader B's abstract existence-and-uniqueness sentence, closed. -/
theorem closure_B_abstract_existence_uniqueness :
    type_of% @ReaderB.Vlasov.reading_abstract_existence_uniqueness :=
  VlasovClosure.closure_B_abstract_existence_uniqueness_of_nonneg nonnegB

/-- Reader B's abstract smoothness sentence (every global solution is smooth), closed. -/
theorem closure_B_abstract_smooth : type_of% @ReaderB.Vlasov.reading_abstract_smooth :=
  VlasovClosure.closure_B_abstract_smooth_of_nonneg nonnegB

end VlasovNonneg

#print axioms VlasovNonneg.core
#print axioms VlasovNonneg.nonnegA
#print axioms VlasovNonneg.nonnegB
#print axioms VlasovNonneg.closure_A_thm_global
#print axioms VlasovNonneg.closure_A_abstract
#print axioms VlasovNonneg.closure_B_uniqueness
#print axioms VlasovNonneg.closure_B_abstract_existence_uniqueness
#print axioms VlasovNonneg.closure_B_abstract_smooth
