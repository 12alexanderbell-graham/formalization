import Closure.VlasovClosureLib
-- Run 2026-12-10T0428Z: verbatim copy of runs/2026-12-03T1428Z/O/vlasov/Transport.lean with the import line replaced by
-- Closure.VlasovClosureLib (the library-environment copy of Closure.Vlasov).

/-!
# Coordinate-transport bridges for family `vlasov` (target O, run 2026-12-03T1428Z)

Proves the named Props of the 0828Z closure (`Closure.Vlasov`):
* `transportA_exist : VlasovClosure.TransportA_exist`
* `transportC_exist : VlasovClosure.TransportC_exist`
* `transportA_back : VlasovClosure.TransportA_back`

Method: `fT s = s.f ∘ Φf`, `ET F = eL.symm ∘ F ∘ Ψf` with time-preserving continuous linear maps;
chain rule within the half-space `{t ≥ 0}` (`comp_fderivWithin`), `UniqueDiffOn` of the slabs
`[0,T) × univ` and `{t ≥ 0}`, the frozen one-sided `derivWithin (Ici 0)` and spatial `fderiv`
as components of the same `fderivWithin` (`time_deriv`, `px_slice`, `pv_slice`, `sp_field`),
change of variables `integral_eL` for `ρ`, `j`, and `L²` transport under the measure-preserving
`eL` (`tendsto_transport`). Converse: `C¹` on `{t ≥ 0}` from all slabs (`c1_of_slabs`).

Consequences: reader A's theorem and abstract modulo only `NonnegA`
(`closure_A_thm_global_of_nonneg`, `closure_A_abstract_of_nonneg`); reader C's existence half
unconditional (`closure_C_existence`), the whole theorem modulo only `LocalUniquenessC`
(`closure_C_thm_global_of_local`).
-/

open scoped ContDiff Topology
open MeasureTheory Filter Set
open OAI.RVM

namespace VlasovTransport

open VlasovClosure

/-! ## Generic chain-rule facts on the half-space `{t ≥ 0}` -/

section Generic

variable {Z Y W Y' : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y']
  [NormedSpace ℝ Y']

/-- The half-space `{t ≥ 0}` in `ℝ × Z`. -/
def Hs (Z : Type*) : Set (ℝ × Z) := {p | 0 ≤ p.1}

theorem hasFD {G : ℝ × Z → Y} (hG : ContDiffOn ℝ 1 G (Hs Z)) {p : ℝ × Z} (hp : 0 ≤ p.1) :
    HasFDerivWithinAt G (fderivWithin ℝ G (Hs Z) p) (Hs Z) p := by
  have hd : DifferentiableOn ℝ G (Hs Z) := by
    first
    | exact hG.differentiableOn one_ne_zero
    | exact hG.differentiableOn le_rfl
  exact (hd p hp).hasFDerivWithinAt

theorem time_hasDeriv {G : ℝ × Z → Y} (hG : ContDiffOn ℝ 1 G (Hs Z)) {t : ℝ} (ht : 0 ≤ t) (z : Z) :
    HasDerivWithinAt (fun t' => G (t', z)) (fderivWithin ℝ G (Hs Z) (t, z) (1, 0)) (Ici 0) t := by
  have hc : HasDerivWithinAt (fun t' : ℝ => (t', z)) ((1 : ℝ), (0 : Z)) (Ici 0) t :=
    (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ z)
  exact (hasFD hG (p := (t, z)) ht).comp_hasDerivWithinAt t hc (fun t' ht' => ht')

theorem time_deriv {G : ℝ × Z → Y} (hG : ContDiffOn ℝ 1 G (Hs Z)) {t : ℝ} (ht : 0 ≤ t) (z : Z) :
    derivWithin (fun t' => G (t', z)) (Ici 0) t = fderivWithin ℝ G (Hs Z) (t, z) (1, 0) :=
  (time_hasDeriv hG ht z).derivWithin (uniqueDiffOn_Ici 0 t ht)

theorem space_hasFDeriv {G : ℝ × Z → Y} (hG : ContDiffOn ℝ 1 G (Hs Z)) {t : ℝ} (ht : 0 ≤ t)
    {c : W → Z} {c' : W →L[ℝ] Z} {y : W} (hc : HasFDerivAt c c' y) :
    HasFDerivAt (fun y => G (t, c y))
      ((fderivWithin ℝ G (Hs Z) (t, c y)).comp ((0 : W →L[ℝ] ℝ).prod c')) y := by
  have h1 : HasFDerivAt (fun y => (t, c y)) ((0 : W →L[ℝ] ℝ).prod c') y :=
    (hasFDerivAt_const t y).prodMk hc
  have h2 := (hasFD hG (p := (t, c y)) ht).comp y h1.hasFDerivWithinAt (s := univ)
    (fun _ _ => ht)
  exact hasFDerivWithinAt_univ.mp h2

theorem space_fderiv {G : ℝ × Z → Y} (hG : ContDiffOn ℝ 1 G (Hs Z)) {t : ℝ} (ht : 0 ≤ t)
    {c : W → Z} {c' : W →L[ℝ] Z} {y : W} (hc : HasFDerivAt c c' y) (w : W) :
    fderiv ℝ (fun y => G (t, c y)) y w = fderivWithin ℝ G (Hs Z) (t, c y) (0, c' w) := by
  rw [(space_hasFDeriv hG ht hc).fderiv]; rfl

/-- Composition with a time-preserving linear map, then an outer linear map, within a set `S`. -/
theorem comp_fderivWithin {G : ℝ × Z → Y} (hG : ContDiffOn ℝ 1 G (Hs Z))
    (Φ : ℝ × W →L[ℝ] ℝ × Z) (hΦ : ∀ p, (Φ p).1 = p.1) (A : Y →L[ℝ] Y') {S : Set (ℝ × W)}
    (hS : ∀ p ∈ S, 0 ≤ p.1) {p : ℝ × W} (hp : p ∈ S) (hU : UniqueDiffWithinAt ℝ S p) (w : ℝ × W) :
    fderivWithin ℝ (fun q => A (G (Φ q))) S p w = A (fderivWithin ℝ G (Hs Z) (Φ p) (Φ w)) := by
  have h0 : 0 ≤ (Φ p).1 := by rw [hΦ]; exact hS p hp
  have h1 := (hasFD hG h0).comp p Φ.hasFDerivAt.hasFDerivWithinAt
    (fun q hq => by show 0 ≤ (Φ q).1; rw [hΦ]; exact hS q hq)
  have h2 := A.hasFDerivAt.comp_hasFDerivWithinAt p h1
  rw [show (fun q => A (G (Φ q))) = ⇑A ∘ G ∘ ⇑Φ from rfl, h2.fderivWithin hU]; rfl

theorem c1_of_slabs {G : ℝ × W → Y} (h : ∀ T : ℝ, 0 < T → ContDiffOn ℝ 1 G (Ico 0 T ×ˢ univ)) :
    ContDiffOn ℝ 1 G (Hs W) := by
  refine contDiffOn_of_locally_contDiffOn fun p hp => ⟨{q | q.1 < p.1 + 1},
    isOpen_lt continuous_fst continuous_const, by simp, ?_⟩
  have hp' : (0 : ℝ) ≤ p.1 := hp
  refine (h (p.1 + 1) (by linarith)).mono ?_
  rintro q ⟨hq1, hq2⟩
  exact ⟨⟨hq1, hq2⟩, trivial⟩

/-! L² transport under a measure-preserving map and a linear map. -/
theorem eLpNorm_transport {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {φ : α → β} (hφ : MeasurePreserving φ μ ν) (A : Y →L[ℝ] Y') {D : β → Y}
    (hD : AEStronglyMeasurable D ν) :
    eLpNorm (fun a => A (D (φ a))) 2 μ ≤ ‖A‖₊ • eLpNorm D 2 ν := by
  rw [← eLpNorm_comp_measurePreserving hD hφ]
  refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul ?_ (Eventually.of_forall fun a => ?_) 2
  · exact A.continuous.comp_aestronglyMeasurable (hD.comp_measurePreserving hφ)
  · exact A.le_opNNNorm _

theorem tendsto_transport {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {φ : α → β} (hφ : MeasurePreserving φ μ ν) (A : Y →L[ℝ] Y') {l : Filter ℝ}
    {D : ℝ → β → Y} (hD : ∀ᶠ t in l, AEStronglyMeasurable (D t) ν)
    (h : Tendsto (fun t => eLpNorm (D t) 2 ν) l (𝓝 0)) :
    Tendsto (fun t => eLpNorm (fun a => A (D t (φ a))) 2 μ) l (𝓝 0) := by
  have h2 : Tendsto (fun t => ((‖A‖₊ : NNReal) : ENNReal) * eLpNorm (D t) 2 ν) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.coe_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => by simp) ?_
  filter_upwards [hD] with t ht
  exact eLpNorm_transport hφ A ht

theorem integral_sq_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → Y}
    (hg : MemLp g 2 μ) : ∫ a, ‖g a‖ ^ 2 ∂μ = (eLpNorm g 2 μ).toReal ^ 2 := by
  rw [hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  have h0 : 0 ≤ ∫ a, ‖g a‖ ^ (2 : ℝ) ∂μ := integral_nonneg fun _ => by positivity
  simp only [ENNReal.toReal_ofNat]
  rw [ENNReal.toReal_ofReal (by positivity)]
  have h1 := Real.rpow_inv_natCast_pow h0 (n := 2) two_ne_zero
  push_cast at h1
  rw [h1]
  congr 1; funext a
  first
  | rfl
  | exact Real.rpow_two _
  | simp

end Generic

/-! ## The coordinate maps -/

noncomputable def Φf : ℝ × V3 × V3 →L[ℝ] ℝ × Phase :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap ((eL : V3 →L[ℝ] Vec).prodMap (eL : V3 →L[ℝ] Vec))
noncomputable def Ψf : ℝ × V3 →L[ℝ] ℝ × Vec :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (eL : V3 →L[ℝ] Vec)
noncomputable def Φb : ℝ × Phase →L[ℝ] ℝ × V3 × V3 :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap ((eL.symm : Vec →L[ℝ] V3).prodMap (eL.symm : Vec →L[ℝ] V3))
noncomputable def Ψb : ℝ × Vec →L[ℝ] ℝ × V3 :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (eL.symm : Vec →L[ℝ] V3)

theorem Φf_apply (p : ℝ × V3 × V3) : Φf p = (p.1, eL p.2.1, eL p.2.2) := rfl
theorem Ψf_apply (p : ℝ × V3) : Ψf p = (p.1, eL p.2) := rfl
theorem Φb_apply (p : ℝ × Phase) : Φb p = (p.1, eL.symm p.2.1, eL.symm p.2.2) := rfl
theorem Ψb_apply (p : ℝ × Vec) : Ψb p = (p.1, eL.symm p.2) := rfl

theorem fT_eq (s : Solution) : fT s = fun q => (ContinuousLinearMap.id ℝ ℝ) (s.f (Φf q)) := rfl
theorem ET_eq (F : Field) : ET F = fun q => (eL.symm : Vec →L[ℝ] V3) (F (Ψf q)) := rfl

theorem eL_eb (i : Fin 3) : eL (Pi.single i 1) = basis i := rfl

theorem mp_eL : MeasurePreserving (fun x : V3 => eL x) volume volume :=
  MeasurePreserving.symm _ mp_eL_symm

theorem mp_eLs : MeasurePreserving (fun x : Vec => eL.symm x) volume volume := mp_eL_symm

theorem uniqueDiffOn_slab {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (T : ℝ) :
    UniqueDiffOn ℝ (Ico 0 T ×ˢ (univ : Set W)) :=
  (uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ

theorem uniqueDiffOn_half {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] :
    UniqueDiffOn ℝ {q : ℝ × W | q.1 ∈ Ici 0} := by
  have : {q : ℝ × W | q.1 ∈ Ici 0} = Ici 0 ×ˢ univ := by ext q; simp
  rw [this]; exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ

/-! ## Derivatives of transported functions -/

section Deriv

variable {s : Solution} {F : Field}

theorem fT_fderivWithin (hf : ContDiffOn ℝ 1 s.f (Hs Phase)) {S : Set (ℝ × V3 × V3)}
    (hS : ∀ p ∈ S, 0 ≤ p.1) {p : ℝ × V3 × V3} (hp : p ∈ S) (hU : UniqueDiffWithinAt ℝ S p)
    (w : ℝ × V3 × V3) :
    fderivWithin ℝ (fT s) S p w = fderivWithin ℝ s.f (Hs Phase) (Φf p) (Φf w) := by
  rw [fT_eq]; exact comp_fderivWithin hf Φf (fun _ => rfl) _ hS hp hU w

theorem ET_fderivWithin (hF : ContDiffOn ℝ 1 F (Hs Vec)) {S : Set (ℝ × V3)}
    (hS : ∀ p ∈ S, 0 ≤ p.1) {p : ℝ × V3} (hp : p ∈ S) (hU : UniqueDiffWithinAt ℝ S p)
    (w : ℝ × V3) :
    fderivWithin ℝ (ET F) S p w = eL.symm (fderivWithin ℝ F (Hs Vec) (Ψf p) (Ψf w)) := by
  rw [ET_eq]; exact comp_fderivWithin hF Ψf (fun _ => rfl) _ hS hp hU w

theorem ETc_fderivWithin (hF : ContDiffOn ℝ 1 F (Hs Vec)) {S : Set (ℝ × V3)}
    (hS : ∀ p ∈ S, 0 ≤ p.1) {p : ℝ × V3} (hp : p ∈ S) (hU : UniqueDiffWithinAt ℝ S p)
    (w : ℝ × V3) (i : Fin 3) :
    fderivWithin ℝ (fun q => ET F q i) S p w = fderivWithin ℝ F (Hs Vec) (Ψf p) (Ψf w) i := by
  have := comp_fderivWithin hF Ψf (fun _ => rfl)
    ((ContinuousLinearMap.proj i : V3 →L[ℝ] ℝ).comp (eL.symm : Vec →L[ℝ] V3)) hS hp hU w
  exact this

theorem ET_fderiv_slice (hF : ContDiffOn ℝ 1 F (Hs Vec)) {t : ℝ} (ht : 0 ≤ t) (x w : V3) :
    fderiv ℝ (fun y => ET F (t, y)) x w =
      eL.symm (fderivWithin ℝ F (Hs Vec) (t, eL x) (0, eL w)) := by
  have h := (eL.symm : Vec →L[ℝ] V3).hasFDerivAt.comp x
    (space_hasFDeriv hF ht (c := fun y : V3 => eL y) (c' := (eL : V3 →L[ℝ] Vec)) (y := x)
      (eL : V3 →L[ℝ] Vec).hasFDerivAt)
  have : (fun y => ET F (t, y)) = (⇑(eL.symm : Vec →L[ℝ] V3)) ∘ (fun y => F (t, eL y)) := rfl
  rw [this, h.fderiv]; rfl

theorem field_slice (hF : ContDiffOn ℝ 1 F (Hs Vec)) {t : ℝ} (ht : 0 ≤ t) (X w : Vec) :
    fderiv ℝ (fun y => F (t, y)) X w = fderivWithin ℝ F (Hs Vec) (t, X) (0, w) :=
  space_fderiv hF ht (c := id) (c' := ContinuousLinearMap.id ℝ Vec) (hasFDerivAt_id X) w

theorem px_slice {g : Particle} (hg : ContDiffOn ℝ 1 g (Hs Phase)) {t : ℝ} (ht : 0 ≤ t)
    (X V w : Vec) :
    fderiv ℝ (fun y => g (t, y, V)) X w = fderivWithin ℝ g (Hs Phase) (t, X, V) (0, w, 0) := by
  have hc : HasFDerivAt (fun y : Vec => (y, V)) ((ContinuousLinearMap.id ℝ Vec).prod 0) X :=
    (hasFDerivAt_id X).prodMk (hasFDerivAt_const V X)
  rw [space_fderiv hg ht hc w]; rfl

theorem pv_slice {g : Particle} (hg : ContDiffOn ℝ 1 g (Hs Phase)) {t : ℝ} (ht : 0 ≤ t)
    (X V w : Vec) :
    fderiv ℝ (fun y => g (t, X, y)) V w = fderivWithin ℝ g (Hs Phase) (t, X, V) (0, 0, w) := by
  have hc : HasFDerivAt (fun y : Vec => (X, y)) ((0 : Vec →L[ℝ] Vec).prod (ContinuousLinearMap.id ℝ Vec)) V :=
    (hasFDerivAt_const X V).prodMk (hasFDerivAt_id V)
  rw [space_fderiv hg ht hc w]; rfl

theorem sp_field (hF : ContDiffOn ℝ 1 F (Hs Vec)) {t : ℝ} (ht : 0 ≤ t) (X : Vec) (a b : Fin 3) :
    spatialPartial (fun y => F (t, y) a) X b = fderivWithin ℝ F (Hs Vec) (t, X) (0, basis b) a := by
  unfold spatialPartial
  rw [fderiv_comp_apply (fieldSlice_diff hF ht X), field_slice hF ht]

end Deriv

/-! ## Vector identities -/

theorem eL_u (v : V3) : eL (ReaderA.Vlasov.u v) = velocity (eL v) := by
  have hq : ReaderA.Vlasov.q v = q (eL v) := by
    unfold ReaderA.Vlasov.q q ReaderA.Vlasov.dot
    rw [EuclideanSpace.real_norm_sq_eq]; simp only [eL_apply, sq]
  unfold ReaderA.Vlasov.u velocity; rw [map_smul, hq]

theorem eL_uC (v : V3) : eL (ReaderC.uf v) = velocity (eL v) := by
  have hq : ReaderC.qf v = q (eL v) := by
    unfold ReaderC.qf q ReaderC.normSq
    rw [EuclideanSpace.real_norm_sq_eq]; simp only [eL_apply]
  unfold ReaderC.uf velocity; rw [map_smul, hq]

theorem uC_apply (v : V3) (i : Fin 3) : ReaderC.uf v i = velocity (eL v) i := by
  rw [← eL_uC]; rfl

theorem eL_cross (a b : V3) : eL (ReaderA.Vlasov.cross a b) = OAI.RVM.cross (eL a) (eL b) := by
  ext i; fin_cases i <;> simp [ReaderA.Vlasov.cross, cross_apply, OAI.RVM.cross, eL_apply]

/-! ## Reader A: identities between reader-A and frozen expressions -/

section IdA

variable {s : Solution} {F : Field}

theorem slabF_U {T t : ℝ} (ht : t ∈ Ico 0 T) (x v : V3) :
    UniqueDiffWithinAt ℝ (ReaderA.Vlasov.slabF T) (t, x, v) :=
  uniqueDiffOn_slab T _ ⟨ht, trivial⟩
theorem slabF_nn (T : ℝ) : ∀ p ∈ ReaderA.Vlasov.slabF T, 0 ≤ p.1 := fun _ hp => hp.1.1
theorem slabV_U {T t : ℝ} (ht : t ∈ Ico 0 T) (x : V3) :
    UniqueDiffWithinAt ℝ (ReaderA.Vlasov.slabV T) (t, x) :=
  uniqueDiffOn_slab T _ ⟨ht, trivial⟩
theorem slabV_nn (T : ℝ) : ∀ p ∈ ReaderA.Vlasov.slabV T, 0 ≤ p.1 := fun _ hp => hp.1.1

theorem vlasovA_eq (hf : ContDiffOn ℝ 1 s.f (Hs Phase)) {T t : ℝ} (ht : t ∈ Ico 0 T) (x v : V3) :
    ReaderA.Vlasov.dtF (ReaderA.Vlasov.slabF T) (fT s) t x v +
      ReaderA.Vlasov.dxF (ReaderA.Vlasov.slabF T) (fT s) t x v (ReaderA.Vlasov.u v) +
      ReaderA.Vlasov.dvF (ReaderA.Vlasov.slabF T) (fT s) t x v
        (ET s.E (t, x) + ReaderA.Vlasov.cross (ReaderA.Vlasov.u v) (ET s.B (t, x))) =
    derivWithin (fun t' => s.f (t', eL x, eL v)) (Ici 0) t +
      (∑ i : Fin 3, velocity (eL v) i * spatialPartial (fun y => s.f (t, y, eL v)) (eL x) i) +
      ∑ i : Fin 3, (s.E (t, eL x) + OAI.RVM.cross (velocity (eL v)) (s.B (t, eL x))) i *
        spatialPartial (fun v' => s.f (t, eL x, v')) (eL v) i := by
  rw [← vlasov_bridge]
  have hU := slabF_U ht x v
  have hp : (t, x, v) ∈ ReaderA.Vlasov.slabF T := ⟨ht, trivial⟩
  unfold ReaderA.Vlasov.dtF ReaderA.Vlasov.dxF ReaderA.Vlasov.dvF
  rw [fT_fderivWithin hf (slabF_nn T) hp hU, fT_fderivWithin hf (slabF_nn T) hp hU,
    fT_fderivWithin hf (slabF_nn T) hp hU, time_deriv hf ht.1, px_slice hf ht.1, pv_slice hf ht.1]
  simp only [Φf_apply, map_zero, map_add, eL_u, eL_cross, ET, ContinuousLinearEquiv.apply_symm_apply,
    Prod.mk_zero_zero, Prod.fst_zero, Prod.snd_zero]

theorem dtA_eq (hF : ContDiffOn ℝ 1 F (Hs Vec)) {T t : ℝ} (ht : t ∈ Ico 0 T) (x : V3) :
    ReaderA.Vlasov.dtV (ReaderA.Vlasov.slabV T) (ET F) t x =
      eL.symm (derivWithin (fun t' => F (t', eL x)) (Ici 0) t) := by
  unfold ReaderA.Vlasov.dtV
  rw [ET_fderivWithin hF (slabV_nn T) ⟨ht, trivial⟩ (slabV_U ht x), time_deriv hF ht.1]
  simp only [Ψf_apply, map_zero]

theorem dxA_eq (hF : ContDiffOn ℝ 1 F (Hs Vec)) {T t : ℝ} (ht : t ∈ Ico 0 T) (x : V3) (i : Fin 3) :
    ReaderA.Vlasov.dxV (ReaderA.Vlasov.slabV T) (ET F) t x i =
      eL.symm (fderivWithin ℝ F (Hs Vec) (t, eL x) (0, basis i)) := by
  unfold ReaderA.Vlasov.dxV ReaderA.Vlasov.eb
  rw [ET_fderivWithin hF (slabV_nn T) ⟨ht, trivial⟩ (slabV_U ht x)]
  simp only [Ψf_apply, eL_eb]

theorem curlA_eq (hF : ContDiffOn ℝ 1 F (Hs Vec)) {T t : ℝ} (ht : t ∈ Ico 0 T) (x : V3) :
    ReaderA.Vlasov.curlV (ReaderA.Vlasov.slabV T) (ET F) t x =
      eL.symm (curl (fun y => F (t, y)) (eL x)) := by
  funext k
  fin_cases k <;>
    simp [ReaderA.Vlasov.curlV, curl, dxA_eq hF ht, sp_field hF ht.1, eL_symm_apply]

theorem divA_eq (hF : ContDiffOn ℝ 1 F (Hs Vec)) {T t : ℝ} (ht : t ∈ Ico 0 T) (x : V3) :
    ReaderA.Vlasov.divV (ReaderA.Vlasov.slabV T) (ET F) t x =
      divergence (fun y => F (t, y)) (eL x) := by
  unfold ReaderA.Vlasov.divV divergence
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dxA_eq hF ht, sp_field hF ht.1]; rfl

theorem divxA_eq (hF : ContDiffOn ℝ 1 F (Hs Vec)) {t : ℝ} (ht : 0 ≤ t) (x : V3) :
    ReaderA.Vlasov.divx (ET F) t x = divergence (fun y => F (t, y)) (eL x) := by
  unfold ReaderA.Vlasov.divx divergence
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ET_fderiv_slice hF ht, sp_field hF ht]; rfl

theorem rhoA_eq (s : Solution) (t : ℝ) (x : V3) :
    ReaderA.Vlasov.rho (fT s) t x = rho (fun z => s.f (t, z)) (eL x) := by
  unfold ReaderA.Vlasov.rho rho
  rw [← integral_eL (fun v => fT s (t, x, v))]; simp [fT]

theorem curA_eq (s : Solution) (t : ℝ) (x : V3) :
    ReaderA.Vlasov.cur (fT s) t x = eL.symm (current (fun z => s.f (t, z)) (eL x)) := by
  unfold ReaderA.Vlasov.cur current
  rw [← ContinuousLinearEquiv.integral_comp_comm eL.symm,
    ← integral_eL (fun v => fT s (t, x, v) • ReaderA.Vlasov.u v)]
  congr 1; funext v
  have hu : ReaderA.Vlasov.u (eL.symm v) = eL.symm (velocity v) := by
    rw [ContinuousLinearEquiv.eq_symm_apply, eL_u, ContinuousLinearEquiv.apply_symm_apply]
  simp [fT, hu]

theorem ET_memLp (h : TimeContinuousL2 F) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun x => ET F (t, x)) 2 volume :=
  (eL.symm : Vec →L[ℝ] V3).comp_memLp' ((tcl2_memLp h ht).comp_measurePreserving mp_eL)

theorem ET_tendsto (h : TimeContinuousL2 F) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    Tendsto (fun t => eLpNorm (fun x => ET F (t, x) - ET F (t₀, x)) 2 volume)
      (𝓝[Ici 0] t₀) (𝓝 0) := by
  have hD : ∀ᶠ t in 𝓝[Ici 0] t₀,
      AEStronglyMeasurable ((fun x => F (t, x)) - (fun x => F (t₀, x))) volume := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ((tcl2_memLp h ht).sub (tcl2_memLp h ht₀)).aestronglyMeasurable
  have := tendsto_transport mp_eL (eL.symm : Vec →L[ℝ] V3) hD (tcl2_tendsto h ht₀)
  refine this.congr fun t => ?_
  first
  | rfl
  | (congr 1; funext x; simp [ET, map_sub]; done)

end IdA

/-! ## Reader A, existence direction -/

theorem transportA_exist : TransportA_exist := by
  intro f0 E0 B0 s hs
  obtain ⟨hf, hE, hB, -, hEL, hBL, hcpt, heq, hi1, hi2, hi3⟩ := hs
  have hf' : ContDiffOn ℝ 1 s.f (Hs Phase) := hf
  have hE' : ContDiffOn ℝ 1 s.E (Hs Vec) := hE
  have hB' : ContDiffOn ℝ 1 s.B (Hs Vec) := hB
  refine ⟨fun T hT => ?_, fun t ht x => ⟨?_, ?_⟩⟩
  · refine
      { T_pos := hT
        f_C1 := hf'.comp Φf.contDiff.contDiffOn (fun p hp => (hp.1.1 : (0 : ℝ) ≤ p.1))
        E_C1 := (eL.symm : Vec →L[ℝ] V3).contDiff.comp_contDiffOn
          (hE'.comp Ψf.contDiff.contDiffOn (fun p hp => (hp.1.1 : (0 : ℝ) ≤ p.1)))
        B_C1 := (eL.symm : Vec →L[ℝ] V3).contDiff.comp_contDiffOn
          (hB'.comp Ψf.contDiff.contDiffOn (fun p hp => (hp.1.1 : (0 : ℝ) ≤ p.1)))
        init_f := fun x v => ?_
        init_E := fun x => ?_
        init_B := fun x => ?_
        vlasov := fun t ht x v => (vlasovA_eq hf' ht x v).trans ((heq t ht.1).1 (eL x) (eL v))
        ampere := fun t ht x => ?_
        faraday := fun t ht x => ?_
        gaussE := fun t ht x => ?_
        gaussB := fun t ht x => ?_
        E_L2 := fun t ht => ET_memLp hEL ht.1
        B_L2 := fun t ht => ET_memLp hBL ht.1
        E_contL2 := fun t₀ ht₀ =>
          (ET_tendsto hEL ht₀.1).mono_left (nhdsWithin_mono _ Ico_subset_Ici_self)
        B_contL2 := fun t₀ ht₀ =>
          (ET_tendsto hBL ht₀.1).mono_left (nhdsWithin_mono _ Ico_subset_Ici_self)
        supp_compact := fun T' _ => ?_ }
    · show s.f (0, eL x, eL v) = f0 (x, v)
      rw [hi1]; simp [datumT]
    · show eL.symm (s.E (0, eL x)) = E0 x
      rw [hi2]; simp [datumT]
    · show eL.symm (s.B (0, eL x)) = B0 x
      rw [hi3]; simp [datumT]
    · rw [dtA_eq hE' ht, curlA_eq hB' ht, curA_eq, ← map_sub, (heq t ht.1).2.1 (eL x), map_neg]
    · rw [dtA_eq hB' ht, curlA_eq hE' ht, ← map_add, (heq t ht.1).2.2.1 (eL x), map_zero]
    · rw [divA_eq hE' ht, rhoA_eq]; exact (heq t ht.1).2.2.2.1 (eL x)
    · rw [divA_eq hB' ht]; exact (heq t ht.1).2.2.2.2 (eL x)
    · obtain ⟨K, hK, hKs⟩ := fT_support hcpt (le_max_right T' 0)
      exact ⟨K, hK, fun t ht x v hne => hKs t ⟨ht.1, ht.2.trans (le_max_left _ _)⟩ x v hne⟩
  · rw [divxA_eq hE' ht, rhoA_eq]; exact (heq t ht).2.2.2.1 (eL x)
  · rw [divxA_eq hB' ht]; exact (heq t ht).2.2.2.2 (eL x)

/-! ## Reader C: identities between reader-C and frozen expressions -/

section IdC

variable {s : Solution} {F : Field}

theorem eL_crossP (a b : V3) : eL (crossProduct a b) = OAI.RVM.cross (eL a) (eL b) := by
  ext i; fin_cases i <;> simp [cross_apply, OAI.RVM.cross, eL_apply]

theorem lorentz_apply (e b : Vec) (v : V3) (i : Fin 3) :
    ReaderC.lorentzF (eL.symm e) (eL.symm b) v i = (e + OAI.RVM.cross (velocity (eL v)) b) i := by
  have h : eL (ReaderC.lorentzF (eL.symm e) (eL.symm b) v) = e + OAI.RVM.cross (velocity (eL v)) b := by
    unfold ReaderC.lorentzF
    rw [map_add, eL_crossP, eL_uC, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [← h]; rfl

theorem domC_nn {W : Type*} : ∀ p ∈ {q : ℝ × W | q.1 ∈ Ici (0 : ℝ)}, 0 ≤ p.1 := fun _ hp => hp

theorem pdP_eq (hf : ContDiffOn ℝ 1 s.f (Hs Phase)) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) (x v : V3)
    (w : ℝ × V3 × V3) :
    ReaderC.pdP (Ici 0) (fT s) t x v w = fderivWithin ℝ s.f (Hs Phase) (t, eL x, eL v) (Φf w) := by
  unfold ReaderC.pdP
  exact fT_fderivWithin hf domC_nn (p := (t, x, v)) ht (uniqueDiffOn_half _ ht) w

theorem vlasovC_eq (hf : ContDiffOn ℝ 1 s.f (Hs Phase)) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) (x v : V3) :
    ReaderC.pdP (Ici 0) (fT s) t x v (1, 0, 0)
      + ∑ i, ReaderC.uf v i * ReaderC.pdP (Ici 0) (fT s) t x v (0, (Pi.single i (1 : ℝ) : V3), 0)
      + ∑ i, ReaderC.lorentzF (ET s.E (t, x)) (ET s.B (t, x)) v i *
          ReaderC.pdP (Ici 0) (fT s) t x v (0, 0, (Pi.single i (1 : ℝ) : V3)) =
    derivWithin (fun t' => s.f (t', eL x, eL v)) (Ici 0) t +
      (∑ i : Fin 3, velocity (eL v) i * spatialPartial (fun y => s.f (t, y, eL v)) (eL x) i) +
      ∑ i : Fin 3, (s.E (t, eL x) + OAI.RVM.cross (velocity (eL v)) (s.B (t, eL x))) i *
        spatialPartial (fun v' => s.f (t, eL x, v')) (eL v) i := by
  have ht' : (0 : ℝ) ≤ t := ht
  congr 1
  congr 1
  · rw [pdP_eq hf ht, time_deriv hf ht']
    simp only [Φf_apply, Prod.fst_zero, Prod.snd_zero, map_zero, Prod.mk_zero_zero]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [uC_apply, pdP_eq hf ht, spatialPartial, px_slice hf ht']
    simp only [Φf_apply, map_zero, eL_eb]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [pdP_eq hf ht, spatialPartial, pv_slice hf ht']
    simp only [Φf_apply, map_zero, eL_eb, ET]
    rw [lorentz_apply]

theorem pdXc_eq (hF : ContDiffOn ℝ 1 F (Hs Vec)) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) (x : V3)
    (w : ℝ × V3) (i : Fin 3) :
    ReaderC.pdX (Ici 0) (fun q => ET F q i) t x w =
      fderivWithin ℝ F (Hs Vec) (t, eL x) (Ψf w) i := by
  unfold ReaderC.pdX
  exact ETc_fderivWithin hF domC_nn (p := (t, x)) ht (uniqueDiffOn_half _ ht) w i

theorem dtC_eq (hF : ContDiffOn ℝ 1 F (Hs Vec)) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) (x : V3)
    (i : Fin 3) :
    ReaderC.pdX (Ici 0) (fun q => ET F q i) t x (1, 0) =
      derivWithin (fun t' => F (t', eL x)) (Ici 0) t i := by
  rw [pdXc_eq hF ht, time_deriv hF ht]
  simp only [Ψf_apply, map_zero]

theorem dF_eq (hF : ContDiffOn ℝ 1 F (Hs Vec)) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) (x : V3)
    (i j : Fin 3) :
    ReaderC.dF (Ici 0) (ET F) i j t x = spatialPartial (fun y => F (t, y) i) (eL x) j := by
  unfold ReaderC.dF
  rw [pdXc_eq hF ht, sp_field hF ht]
  simp only [Ψf_apply, eL_eb]

theorem curlC_eq (hF : ContDiffOn ℝ 1 F (Hs Vec)) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) (x : V3) :
    ReaderC.curlF (Ici 0) (ET F) t x = eL.symm (curl (fun y => F (t, y)) (eL x)) := by
  funext k
  fin_cases k <;> simp [ReaderC.curlF, dF_eq hF ht, curl, eL_symm_apply]

theorem divC_eq (hF : ContDiffOn ℝ 1 F (Hs Vec)) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) (x : V3) :
    ReaderC.divF (Ici 0) (ET F) t x = divergence (fun y => F (t, y)) (eL x) := by
  unfold ReaderC.divF divergence
  exact Finset.sum_congr rfl fun j _ => dF_eq hF ht x j j

theorem slice_cont (hf : ContDiffOn ℝ 1 s.f (Hs Phase)) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun z : Phase => s.f (t, z)) :=
  hf.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ht)

theorem slice_cs (hcpt : CompactOnFiniteHorizons s) {t : ℝ} (ht : 0 ≤ t) :
    HasCompactSupport (fun z : Phase => s.f (t, z)) := by
  obtain ⟨K, hK, hKs⟩ := hcpt t ht
  exact hK.of_isClosed_subset (isClosed_tsupport _) (hKs t ⟨ht, le_rfl⟩)

theorem curC_eq {t : ℝ} (hc : Continuous (fun z : Phase => s.f (t, z)))
    (hcs : HasCompactSupport (fun z : Phase => s.f (t, z))) (x : V3) (i : Fin 3) :
    (∫ v, ReaderC.uf v i * fT s (t, x, v)) = current (fun z => s.f (t, z)) (eL x) i := by
  have h1 := (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).integral_comp_comm
    (current_integrable hc hcs (eL x))
  have h2 : current (fun z => s.f (t, z)) (eL x) i =
      (EuclideanSpace.proj i : Vec →L[ℝ] ℝ) (∫ v : Vec, s.f (t, eL x, v) • velocity v) := rfl
  rw [h2, ← h1, ← integral_eL (fun v => ReaderC.uf v i * fT s (t, x, v))]
  congr 1; funext v
  simp [fT, uC_apply, mul_comm]

theorem fint_C {t : ℝ} (hc : Continuous (fun z : Phase => s.f (t, z)))
    (hcs : HasCompactSupport (fun z : Phase => s.f (t, z))) (x : V3) :
    Integrable (fun v => fT s (t, x, v)) volume ∧
      ∀ i, Integrable (fun v => ReaderC.uf v i * fT s (t, x, v)) volume := by
  refine ⟨?_, fun i => ?_⟩
  · have h := rho_integrable hc hcs (eL x)
    exact (mp_eL.integrable_comp h.aestronglyMeasurable).2 h
  · have h := (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).integrable_comp (current_integrable hc hcs (eL x))
    have h2 := (mp_eL.integrable_comp h.aestronglyMeasurable).2 h
    refine h2.congr (Eventually.of_forall fun v => ?_)
    simp [fT, uC_apply, mul_comm]

theorem ET_int_tendsto (h : TimeContinuousL2 F) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    Tendsto (fun t => ∫ x, ‖ET F (t, x) - ET F (t₀, x)‖ ^ 2) (𝓝[Ici 0] t₀) (𝓝 0) := by
  have h2 : Tendsto (fun t => (eLpNorm (fun x => ET F (t, x) - ET F (t₀, x)) 2 volume).toReal ^ 2)
      (𝓝[Ici 0] t₀) (𝓝 0) := by
    have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ET_tendsto h ht₀)).pow 2
    simpa using this
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (integral_sq_eq ((ET_memLp h ht).sub (ET_memLp h ht₀))).symm

end IdC

/-! ## Reader C, existence direction -/

theorem transportC_exist : TransportC_exist := by
  intro f0 E0 B0 s hs
  obtain ⟨hf, hE, hB, hnn, hEL, hBL, hcpt, heq, hi1, hi2, hi3⟩ := hs
  have hf' : ContDiffOn ℝ 1 s.f (Hs Phase) := hf
  have hE' : ContDiffOn ℝ 1 s.E (Hs Vec) := hE
  have hB' : ContDiffOn ℝ 1 s.B (Hs Vec) := hB
  refine
    { f_cd := hf'.comp Φf.contDiff.contDiffOn (fun p hp => (hp : (0 : ℝ) ≤ p.1))
      E_cd := (eL.symm : Vec →L[ℝ] V3).contDiff.comp_contDiffOn
        (hE'.comp Ψf.contDiff.contDiffOn (fun p hp => (hp : (0 : ℝ) ≤ p.1)))
      B_cd := (eL.symm : Vec →L[ℝ] V3).contDiff.comp_contDiffOn
        (hB'.comp Ψf.contDiff.contDiffOn (fun p hp => (hp : (0 : ℝ) ≤ p.1)))
      f_nonneg := fun q hq => hnn q.1 hq _
      f_int := fun t ht x => fint_C (slice_cont hf' ht) (slice_cs hcpt ht) x
      f_supp := fun T' hT' => ?_
      vlasov := fun t ht x v => (vlasovC_eq hf' ht x v).trans ((heq t ht).1 (eL x) (eL v))
      ampere := fun t ht x i => ?_
      faraday := fun t ht x i => ?_
      gauss := fun t ht x => ?_
      divB := fun t ht x => ?_
      E_L2 := fun t ht => ET_memLp hEL ht
      B_L2 := fun t ht => ET_memLp hBL ht
      E_cont := fun t0 ht0 => ET_int_tendsto hEL ht0
      B_cont := fun t0 ht0 => ET_int_tendsto hBL ht0
      init := fun _ => ⟨fun x v => ?_, fun x => ?_, fun x => ?_⟩ }
  · obtain ⟨K, hK, hKs⟩ := fT_support hcpt hT'
    exact ⟨K, hK, fun t ht htT x v hne => hKs t ⟨ht, htT⟩ x v hne⟩
  · have ht' : (0 : ℝ) ≤ t := ht
    rw [dtC_eq hE' ht, curlC_eq hB' ht, curC_eq (slice_cont hf' ht') (slice_cs hcpt ht'), eL_symm_apply]
    have h := congrArg (fun w : Vec => w i) ((heq t ht').2.1 (eL x))
    first
    | (simp only [PiLp.sub_apply, PiLp.neg_apply] at h; exact h)
    | simpa using h
  · have ht' : (0 : ℝ) ≤ t := ht
    rw [dtC_eq hB' ht, curlC_eq hE' ht, eL_symm_apply]
    have h := congrArg (fun w : Vec => w i) ((heq t ht').2.2.1 (eL x))
    first
    | (simp only [PiLp.add_apply, PiLp.zero_apply] at h; exact h)
    | simpa using h
  · rw [divC_eq hE' ht, (heq t ht).2.2.2.1 (eL x), ← rhoA_eq]; rfl
  · rw [divC_eq hB' ht]; exact (heq t ht).2.2.2.2 (eL x)
  · show s.f (0, eL x, eL v) = f0 x v
    rw [hi1]; simp [datumT]
  · show eL.symm (s.E (0, eL x)) = E0 x
    rw [hi2]; simp [datumT]
  · show eL.symm (s.B (0, eL x)) = B0 x
    rw [hi3]; simp [datumT]

/-! ## Reader A, converse direction -/

theorem tcl2_back {G : ℝ × V3 → V3}
    (hL : ∀ T : ℝ, 0 < T → ∀ t ∈ Ico 0 T, MemLp (fun x => G (t, x)) 2 volume)
    (hc : ∀ T : ℝ, 0 < T → ∀ t₀ ∈ Ico 0 T,
      Tendsto (fun t => eLpNorm (fun x => G (t, x) - G (t₀, x)) 2 volume) (𝓝[Ico 0 T] t₀) (𝓝 0)) :
    TimeContinuousL2 (fun p => eL (G (Ψb p))) := by
  refine tcl2_of (fun t ht => ?_) (fun t₀ ht₀ => ?_)
  · have hm : MemLp (fun x => G (t, x)) 2 volume := hL (t + 1) (by linarith) t ⟨ht, by linarith⟩
    exact (eL : V3 →L[ℝ] Vec).comp_memLp' (hm.comp_measurePreserving mp_eLs)
  · have hT : (0 : ℝ) < t₀ + 1 := by linarith
    have hmem : t₀ ∈ Ico 0 (t₀ + 1) := ⟨ht₀, by linarith⟩
    have hfil : 𝓝[Ici 0] t₀ = 𝓝[Ico 0 (t₀ + 1)] t₀ := by
      rw [nhdsWithin_restrict (Ici 0) (show t₀ ∈ Iio (t₀ + 1) by simp) isOpen_Iio, Ici_inter_Iio]
    rw [hfil]
    have hD : ∀ᶠ t in 𝓝[Ico 0 (t₀ + 1)] t₀,
        AEStronglyMeasurable (fun x => G (t, x) - G (t₀, x)) volume := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ((hL _ hT t ht).sub (hL _ hT t₀ hmem)).aestronglyMeasurable
    have := tendsto_transport mp_eLs (eL : V3 →L[ℝ] Vec) hD (hc _ hT t₀ hmem)
    refine this.congr fun t => ?_
    first
    | rfl
    | (congr 1; funext x; simp [Ψb_apply, map_sub]; done)

theorem transportA_back : TransportA_back := by
  intro f0 E0 B0 f E B h hpos
  have hfV : ContDiffOn ℝ 1 f (Hs (V3 × V3)) := c1_of_slabs fun T hT => (h T hT).f_C1
  have hEV : ContDiffOn ℝ 1 E (Hs V3) := c1_of_slabs fun T hT => (h T hT).E_C1
  have hBV : ContDiffOn ℝ 1 B (Hs V3) := c1_of_slabs fun T hT => (h T hT).B_C1
  generalize hs' : solT f E B = s'
  have hsf : s'.f = fun p => f (Φb p) := by rw [← hs']; rfl
  have hsE : s'.E = fun p => eL (E (Ψb p)) := by rw [← hs']; rfl
  have hsB : s'.B = fun p => eL (B (Ψb p)) := by rw [← hs']; rfl
  have hf' : ContDiffOn ℝ 1 s'.f (Hs Phase) := by
    rw [hsf]; exact hfV.comp Φb.contDiff.contDiffOn (fun p hp => (hp : (0 : ℝ) ≤ p.1))
  have hE' : ContDiffOn ℝ 1 s'.E (Hs Vec) := by
    rw [hsE]
    exact (eL : V3 →L[ℝ] Vec).contDiff.comp_contDiffOn
      (hEV.comp Ψb.contDiff.contDiffOn (fun p hp => (hp : (0 : ℝ) ≤ p.1)))
  have hB' : ContDiffOn ℝ 1 s'.B (Hs Vec) := by
    rw [hsB]
    exact (eL : V3 →L[ℝ] Vec).contDiff.comp_contDiffOn
      (hBV.comp Ψb.contDiff.contDiffOn (fun p hp => (hp : (0 : ℝ) ≤ p.1)))
  have hfT : fT s' = f := by rw [← hs']; funext p; simp [fT, solT]
  have hET : ET s'.E = E := by rw [← hs']; funext p; simp [ET, solT]
  have hBT : ET s'.B = B := by rw [← hs']; funext p; simp [ET, solT]
  refine ⟨hf', hE', hB', fun t ht z => ?_, ?_, ?_, fun T hT => ?_, fun t ht => ?_, fun z => ?_,
    fun x => ?_, fun x => ?_⟩
  · rw [hsf]; exact hpos t ht _ _
  · rw [hsE]
    exact tcl2_back (fun T hT t ht => (h T hT).E_L2 t ht) (fun T hT t₀ ht₀ => (h T hT).E_contL2 t₀ ht₀)
  · rw [hsB]
    exact tcl2_back (fun T hT t ht => (h T hT).B_L2 t ht) (fun T hT t₀ ht₀ => (h T hT).B_contL2 t₀ ht₀)
  · obtain ⟨K, hK, hKs⟩ := (h (T + 1) (by linarith)).supp_compact T (by linarith)
    have hK' : IsCompact ((fun z : V3 × V3 => (eL z.1, eL z.2)) '' K) := hK.image (by fun_prop)
    refine ⟨_, hK', fun t ht => closure_minimal (fun z hz => ?_) hK'.isClosed⟩
    have hz' : f (t, eL.symm z.1, eL.symm z.2) ≠ 0 := by
      have hz2 : s'.f (t, z) ≠ 0 := hz
      rw [hsf] at hz2; exact hz2
    exact ⟨(eL.symm z.1, eL.symm z.2), hKs t ht _ _ hz', by simp⟩
  · have hT : (0 : ℝ) < t + 1 := by linarith
    have htI : t ∈ Ico 0 (t + 1) := ⟨ht, by linarith⟩
    have hsol := h (t + 1) hT
    refine ⟨fun X V => ?_, fun X => ?_, fun X => ?_, fun X => ?_, fun X => ?_⟩
    · have hv := hsol.vlasov t htI (eL.symm X) (eL.symm V)
      rw [← hfT, ← hET, ← hBT, vlasovA_eq hf' htI] at hv
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hv
    · apply eL.symm.injective
      rw [map_sub, map_neg]
      have ha := hsol.ampere t htI (eL.symm X)
      rw [← hfT, ← hET, ← hBT, dtA_eq hE' htI, curlA_eq hB' htI, curA_eq] at ha
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using ha
    · apply eL.symm.injective
      rw [map_add, map_zero]
      have ha := hsol.faraday t htI (eL.symm X)
      rw [← hET, ← hBT, dtA_eq hB' htI, curlA_eq hE' htI] at ha
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using ha
    · have hg := hsol.gaussE t htI (eL.symm X)
      rw [← hfT, ← hET, divA_eq hE' htI, rhoA_eq] at hg
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hg
    · have hg := hsol.gaussB t htI (eL.symm X)
      rw [← hBT, divA_eq hB' htI] at hg
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hg
  · rw [hsf]
    show f (0, eL.symm z.1, eL.symm z.2) = f0 (eL.symm z.1, eL.symm z.2)
    exact (h 1 one_pos).init_f _ _
  · rw [hsE]
    show eL (E (0, eL.symm x)) = eL (E0 (eL.symm x))
    rw [(h 1 one_pos).init_E]
  · rw [hsB]
    show eL (B (0, eL.symm x)) = eL (B0 (eL.symm x))
    rw [(h 1 one_pos).init_B]

/-! ## The readings, modulo what is left -/

/-- Reader A's theorem, modulo only positivity propagation `NonnegA`. -/
theorem closure_A_thm_global_of_nonneg (hN : NonnegA) :
    type_of% @ReaderA.Vlasov.reading_thm_global :=
  closure_A_thm_global_of transportA_exist transportA_back hN

/-- Reader A's abstract statement, modulo only `NonnegA`. -/
theorem closure_A_abstract_of_nonneg (hN : NonnegA) :
    type_of% @ReaderA.Vlasov.reading_abstract_vlasov :=
  closure_A_abstract_of transportA_exist transportA_back hN

/-- Reader C's existence half (with smoothness and compact support), unconditionally
(from the frozen theorem). -/
theorem closure_C_existence : type_of% (closure_C_existence_of transportC_exist) :=
  closure_C_existence_of transportC_exist

/-- Reader C's whole theorem, modulo only local uniqueness `LocalUniquenessC`. -/
theorem closure_C_thm_global_of_local (hL : LocalUniquenessC) :
    type_of% @ReaderC.reading_thm_global :=
  closure_C_thm_global_of transportC_exist hL

end VlasovTransport

#print axioms VlasovTransport.transportA_exist
#print axioms VlasovTransport.transportC_exist
#print axioms VlasovTransport.transportA_back
#print axioms VlasovTransport.closure_A_thm_global_of_nonneg
#print axioms VlasovTransport.closure_A_abstract_of_nonneg
#print axioms VlasovTransport.closure_C_existence
#print axioms VlasovTransport.closure_C_thm_global_of_local
