import Readings.vlasov
import OAI.Analysis.VlasovMaxwell.Main
-- Run 2026-12-10T0428Z: verbatim copy of runs/2026-12-03T0828Z/O/vlasov/closure/Closure.lean with the comparator challenge import replaced by
-- OpenAI's library module (which restates the challenge's declarations), so that library theorems can be used alongside it.

/-!
# Closure of family `vlasov` (target O, challenge `VlasovMaxwell`, scope document 362)

Frozen theorem: `OAI.RVM.global_classical_solution`. Readers A, B, C (`Readings.vlasov`).

## Audit of the frozen statement (all proved below)
* `zero_datum_admissible`: `Admissible ⟨0, 0, 0⟩` (the hypothesis is satisfiable).
* `zero_classical`: the zero solution is `Classical` for the zero datum (the solution class is
  not vacuous); `zero_datum_solution_zero`: by the frozen uniqueness every classical solution of
  the zero datum vanishes for `t ≥ 0`.
* `rho_integrable`, `current_integrable`, `admissible_rho_genuine`: for continuous compactly
  supported `g`, `v ↦ g (x, v)` and `v ↦ g (x, v) • velocity v` are integrable, so `rho` and
  `current` are genuine Bochner integrals (no junk 0) for admissible data and, via
  `CompactOnFiniteHorizons` and `C¹`, for classical solutions.
* Term-by-term comparison of `Equations` with the three readers: same system (constants 1,
  `∂ₜE − ∇×B = −j`, `∂ₜB + ∇×E = 0`, `∇·E = ρ`, `∇·B = 0`, Lorentz force `E + v̂ × B`,
  `v̂ = v/√(1+|v|²)`, standard cross product and curl components). For reader B (same space
  `EuclideanSpace ℝ (Fin 3)`) the identity is proved in Lean (`vlasov_bridge`, `curlB_eq`,
  `divB_eq`, `RB.globalSol_of`, `RB.classical_of`).
* Finding (frozen weaker than "unique among classical solutions" in a stated way): the frozen
  `Classical` contains `0 ≤ f` for `t ≥ 0`, so the frozen uniqueness is among NONNEGATIVE
  classical solutions. Readers A and B quantify uniqueness over classical solutions without a
  sign condition. Mathematically equivalent (positivity is transported along characteristics),
  but that fact is not in the frozen statement: recorded as the named Props `NonnegB`, `NonnegA`.
* Finding: the frozen uniqueness is among GLOBAL classical solutions only (on `[0, ∞)`); local
  uniqueness on `[0, T)` is not stated (reader C reads it into the theorem: `LocalUniquenessC`).
  Scope document 362 says "unique among classical solutions", consistent with the frozen global
  version; reader A notes that local uniqueness belongs to the paper's continuation proposition,
  not to the theorem.

## Links, reader theorem → frozen theorem / gap
Reader B (`ReaderB.Vlasov`, same `EuclideanSpace`, curried functions):
* `reading_thm_global_existence` → CLOSED `closure_B_existence` (from
  `global_classical_solution`; bridges `RB.admissible_of`, `RB.globalSol_of`, L² bridge
  `tcl2_memLp`/`tcl2_tendsto`, compact support, smoothness on `Icc 0 T ×ˢ univ`).
* `reading_thm_global_uniqueness` → OPEN (c), proved modulo `NonnegB`:
  `closure_B_uniqueness_of_nonneg`. Reader B's class ⊆ frozen class once `f ≥ 0`
  (`RB.classical_of`, incl. building the `Lp`-valued curve `tcl2_of`); the only missing fact is
  positivity preservation for reader B's solutions.
* `reading_abstract_existence_uniqueness` → OPEN (c), modulo `NonnegB`
  (`closure_B_abstract_existence_uniqueness_of_nonneg`).
* `reading_abstract_smooth` (smoothness of EVERY global solution) → OPEN (c), modulo `NonnegB`
  (`closure_B_abstract_smooth_of_nonneg`: such a solution agrees with the frozen one for `t ≥ 0`).

Reader A (`ReaderA.Vlasov`, `V3 = Fin 3 → ℝ` with sup norm, slabs `[0,T)` for all `T > 0`):
* Data bridge PROVED: `admissible_A` (via `admissible_T`: coordinate change `eL`, bounds on all
  iterated derivatives, `MemLp` under the measure-preserving `eL`, divergence by the chain rule,
  `ρ` by `integral_eL`).
* `reading_thm_global` → OPEN (c), proved modulo `TransportA_exist`, `TransportA_back`, `NonnegA`
  (`closure_A_thm_global_of`); smoothness on `[0,T]` and compact support of the transported
  solution are proved (`fT_smooth`, `ET_smooth`, `fT_support`). Missing: (A1) the coordinate
  transport of the equations, written with `fderivWithin` on `[0,T) × ℝ³(×ℝ³)` versus the frozen
  `derivWithin (Ici 0)` and full spatial `fderiv` (chain rule through `eL`, `UniqueDiffOn` of the
  slab, components of `fderivWithin`), of `ρ`, `j` (change of variables, done for `ρ` in
  `integral_eL`) and of `L²` continuity in the sup norm; (A2) the converse transport, including
  `ContDiffOn` on `{t ≥ 0}` from all slabs (`contDiffOn_of_locally_contDiffOn`); (A3) positivity.
  Time box, not a mathematical obstacle for A1/A2.
* `reading_abstract_vlasov` → OPEN (c), same Props (`closure_A_abstract_of`).

Reader C (`ReaderC`, `V3 = Fin 3 → ℝ`, class with `f ≥ 0`, uniqueness among solutions on
`[0,T₁)`, `[0,T₂)`):
* Data bridge PROVED: `admissible_C`.
* `reading_thm_global`, existence half → OPEN (c) modulo `TransportC_exist`
  (`closure_C_existence_of`; smoothness on `DomP (Icc 0 T)` incl. `T = 0` and compact support
  proved). Missing: the coordinate transport of the equations (`fderivWithin` on `{t ≥ 0}` in
  `V3` coordinates, componentwise Maxwell), integrability of the `v`-slices (proved in frozen
  coordinates: `rho_integrable`, `current_integrable`) and `∫ ‖E t − E t₀‖² → 0` in the sup norm.
* `reading_thm_global`, uniqueness half → NO FROZEN STATEMENT (local uniqueness on finite
  intervals): `LocalUniquenessC`; the whole theorem is proved modulo both Props
  (`closure_C_thm_global_of`). Not derivable from the frozen global uniqueness: a solution on
  `[0, T)` need not extend to a global classical one with data in the frozen class (its time
  slices are only `C¹`, not admissible data).

Abstract sentences ("without size or symmetry restrictions", "resolves the large-data problem"):
covered by the universal quantification over admissible data; scope document 362 states
"No smallness, symmetry, or neutrality assumption is imposed" (disclosed).
-/

namespace VlasovClosure

open scoped ContDiff Topology
open MeasureTheory Filter Set
open OAI.RVM


theorem clm_expand (L : Vec →L[ℝ] ℝ) (w : Vec) : L w = ∑ i : Fin 3, w i * L (basis i) := by
  have hw : w = ∑ i : Fin 3, w i • basis i := by
    ext j
    fin_cases j <;> simp [basis, Fin.sum_univ_three]
  conv_lhs => rw [hw]
  simp [map_sum, map_smul, smul_eq_mul]

theorem fderiv_comp_apply {F : Vec → Vec} {x : Vec} (hF : DifferentiableAt ℝ F x) (k : Fin 3)
    (w : Vec) : fderiv ℝ (fun y => F y k) x w = fderiv ℝ F x w k := by
  have h := ((EuclideanSpace.proj k : Vec →L[ℝ] ℝ).hasFDerivAt.comp x hF.hasFDerivAt).fderiv
  have h2 : (fun y => F y k) = (EuclideanSpace.proj k : Vec →L[ℝ] ℝ) ∘ F := rfl
  rw [h2, h]; rfl

theorem single_eq (i : Fin 3) : EuclideanSpace.single i (1 : ℝ) = basis i := rfl
theorem crossB_eq (a b : Vec) : ReaderB.Vlasov.cross a b = cross a b := rfl
theorem uB_eq (v : Vec) : ReaderB.Vlasov.u v = velocity v := rfl

theorem curlB_eq {F : Vec → Vec} {x : Vec} (hF : DifferentiableAt ℝ F x) :
    ReaderB.Vlasov.curl F x = curl F x := by
  ext k; fin_cases k <;>
    simp [ReaderB.Vlasov.curl, ReaderB.Vlasov.part, curl, spatialPartial, fderiv_comp_apply hF, single_eq]

theorem divB_eq {F : Vec → Vec} {x : Vec} (hF : DifferentiableAt ℝ F x) :
    ReaderB.Vlasov.div F x = divergence F x := by
  simp [ReaderB.Vlasov.div, ReaderB.Vlasov.part, divergence, spatialPartial, fderiv_comp_apply hF, single_eq]

theorem slice_contDiff {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : ℝ × X → Y} (hG : ContDiffOn ℝ 1 G {z | 0 ≤ z.1}) {φ : Z → ℝ × X} (hφ : ContDiff ℝ 1 φ)
    (h0 : ∀ y, 0 ≤ (φ y).1) : Differentiable ℝ (G ∘ φ) := by
  have h := hG.comp_contDiff hφ h0
  first
  | exact h.differentiable one_ne_zero
  | exact h.differentiable le_rfl

theorem fieldSlice_diff {F : Field} (hF : ContDiffOn ℝ 1 F fieldHalfSpace) {t : ℝ} (ht : 0 ≤ t) :
    Differentiable ℝ (fun y => F (t, y)) :=
  slice_contDiff (G := F) hF (φ := fun y : Vec => (t, y)) (contDiff_const.prodMk contDiff_id)
    (fun _ => ht)


/-! L² bridges -/
theorem tcl2_memLp {F : Field} (h : TimeContinuousL2 F) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun x => F (t, x)) 2 volume := by
  obtain ⟨F₂, -, hae⟩ := h
  exact (Lp.memLp (F₂ t)).ae_eq (hae t ht)

theorem tcl2_tendsto {F : Field} (h : TimeContinuousL2 F) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    Tendsto (fun t => eLpNorm ((fun x => F (t, x)) - (fun x => F (t₀, x))) 2 volume)
      (𝓝[Ici 0] t₀) (𝓝 0) := by
  obtain ⟨F₂, hc, hae⟩ := h
  have hT : Tendsto (fun t => edist (F₂ t) (F₂ t₀)) (𝓝[Ici 0] t₀) (𝓝 0) :=
    tendsto_iff_edist_tendsto_0.1 (hc t₀ ht₀)
  refine hT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Lp.edist_def]
  exact eLpNorm_congr_ae ((hae t ht).sub (hae t₀ ht₀))

theorem tcl2_of {F : Field} (hL : ∀ t, 0 ≤ t → MemLp (fun x => F (t, x)) 2 volume)
    (hc : ∀ t₀, 0 ≤ t₀ → Tendsto (fun t => eLpNorm ((fun x => F (t, x)) - (fun x => F (t₀, x))) 2 volume)
      (𝓝[Ici 0] t₀) (𝓝 0)) : TimeContinuousL2 F := by
  classical
  let F₂ : ℝ → Lp Vec 2 (volume : Measure Vec) := fun t =>
    if h : 0 ≤ t then (hL t h).toLp _ else 0
  have hF₂ : ∀ t (ht : 0 ≤ t), F₂ t = (hL t ht).toLp _ := fun t ht => dif_pos ht
  refine ⟨F₂, ?_, fun t ht => ?_⟩
  · intro t₀ ht₀
    have ht₀' : (0 : ℝ) ≤ t₀ := ht₀
    refine tendsto_iff_edist_tendsto_0.2 ((hc t₀ ht₀').congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) ≤ t := ht
    rw [Lp.edist_def, hF₂ t ht', hF₂ t₀ ht₀']
    exact (eLpNorm_congr_ae (((hL t ht').coeFn_toLp).sub ((hL t₀ ht₀').coeFn_toLp))).symm
  · rw [hF₂ t ht]; exact (hL t ht).coeFn_toLp

/-! ## Audit of the frozen statement -/

/-- The zero datum is admissible (non-vacuity of `Admissible`). -/
theorem zero_datum_admissible : Admissible ⟨0, 0, 0⟩ := by
  have hbs : BoundedSmooth (0 : Vec → Vec) :=
    ⟨contDiff_const, fun n => ⟨0, fun x => by simp [iteratedFDeriv_zero]⟩⟩
  refine ⟨contDiff_const, HasCompactSupport.zero, fun _ => le_rfl, hbs, hbs, MemLp.zero,
    MemLp.zero, fun x => ?_, fun x => ?_⟩ <;>
    simp [divergence, spatialPartial, rho]

/-- The zero solution. -/
def zeroSol : Solution := ⟨0, 0, 0⟩

/-- The zero solution is a classical solution for the zero datum (non-vacuity of `Classical`). -/
theorem zero_classical : Classical ⟨0, 0, 0⟩ zeroSol := by
  have hc : TimeContinuousL2 (0 : Field) :=
    tcl2_of (fun t _ => by simpa using (MemLp.zero : MemLp (0 : Vec → Vec) 2 volume))
      (fun t₀ _ => by simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ENNReal)) _ _))
  refine ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, fun _ _ _ => le_rfl, hc, hc,
    fun T _ => ⟨∅, isCompact_empty, fun t _ => by simp [zeroSol]⟩, fun t _ => ?_, fun _ => rfl,
    fun _ => rfl, fun _ => rfl⟩
  refine ⟨fun x v => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩ <;>
    simp [zeroSol, spatialPartial, curl, divergence, current, rho]

/-- `rho g x` is the integral of an integrable function for continuous compactly supported `g`
(no junk value of the Bochner integral). -/
theorem slice_hasCompactSupport {g : Phase → ℝ} (hs : HasCompactSupport g) (x : Vec) :
    HasCompactSupport (fun v => g (x, v)) :=
  HasCompactSupport.intro (hs.isCompact.image continuous_snd) fun v hv => by
    apply image_eq_zero_of_notMem_tsupport
    intro h; exact hv ⟨(x, v), h, rfl⟩

theorem rho_integrable {g : Phase → ℝ} (hc : Continuous g) (hs : HasCompactSupport g) (x : Vec) :
    Integrable (fun v => g (x, v)) :=
  (hc.comp (Continuous.prodMk_right x)).integrable_of_hasCompactSupport (slice_hasCompactSupport hs x)

theorem velocity_continuous : Continuous velocity := by
  have h1 : Continuous fun v : Vec => q v := by unfold q; fun_prop
  have h2 : ∀ v, q v ≠ 0 := fun v => (Real.sqrt_pos.2 (by positivity)).ne'
  show Continuous fun v => (q v)⁻¹ • v
  exact (h1.inv₀ h2).smul continuous_id

theorem current_integrable {g : Phase → ℝ} (hc : Continuous g) (hs : HasCompactSupport g) (x : Vec) :
    Integrable (fun v => g (x, v) • velocity v) :=
  ((hc.comp (Continuous.prodMk_right x)).smul velocity_continuous).integrable_of_hasCompactSupport
    ((slice_hasCompactSupport hs x).smul_right)

/-- For an admissible datum, `rho d.f₀ x` is a genuine integral. -/
theorem admissible_rho_genuine {d : Datum} (hd : Admissible d) (x : Vec) :
    Integrable (fun v => d.f₀ (x, v)) :=
  rho_integrable hd.1.continuous hd.2.1 x

/-- For the zero datum the frozen theorem's unique solution is zero for `t ≥ 0`. -/
theorem zero_datum_solution_zero (s : Solution) (hs : Classical ⟨0, 0, 0⟩ s) :
    SameNonnegativeTime s zeroSol := by
  obtain ⟨s₀, _, _, hu⟩ := global_classical_solution _ zero_datum_admissible
  have h1 := hu s hs; have h2 := hu zeroSol zero_classical
  intro t ht
  refine ⟨fun z => ?_, fun x => ?_, fun x => ?_⟩
  · rw [← (h1 t ht).1 z, (h2 t ht).1 z]
  · rw [← (h1 t ht).2.1 x, (h2 t ht).2.1 x]
  · rw [← (h1 t ht).2.2 x, (h2 t ht).2.2 x]


/-! ## Reader B (same space `EuclideanSpace ℝ (Fin 3)`, curried functions) -/

theorem vlasov_bridge (g : Particle) (t : ℝ) (EE BB x v : Vec) (D : ℝ) :
    D + fderiv ℝ (fun y => g (t, y, v)) x (velocity v) +
      fderiv ℝ (fun w => g (t, x, w)) v (EE + cross (velocity v) BB) =
    D + (∑ i : Fin 3, velocity v i * spatialPartial (fun y => g (t, y, v)) x i) +
      ∑ i : Fin 3, (EE + cross (velocity v) BB) i * spatialPartial (fun v' => g (t, x, v')) v i := by
  rw [clm_expand (fderiv ℝ (fun y => g (t, y, v)) x) (velocity v),
    clm_expand (fderiv ℝ (fun w => g (t, x, w)) v)]
  rfl

theorem smooth_diff {F : Vec → Vec} (h : ContDiff ℝ ∞ F) : Differentiable ℝ F := by
  first
  | exact h.differentiable (by simp)
  | exact h.differentiable (by decide)

theorem set_P : (Ici (0 : ℝ) ×ˢ (univ : Set Phase)) = particleHalfSpace := by
  ext z; simp [particleHalfSpace]
theorem set_F : (Ici (0 : ℝ) ×ˢ (univ : Set Vec)) = fieldHalfSpace := by
  ext z; simp [fieldHalfSpace]
theorem slab_P (T : ℝ) : (Icc (0 : ℝ) T ×ˢ (univ : Set Phase)) = particleSlab T := by
  ext z; simp [particleSlab]
theorem slab_F (T : ℝ) : (Icc (0 : ℝ) T ×ˢ (univ : Set Vec)) = fieldSlab T := by
  ext z; simp [fieldSlab]

namespace RB

/-- The frozen datum of reader B's datum (uncurrying `f₀`). -/
def datumOf (f₀ : Vec → Vec → ℝ) (E₀ B₀ : Vec → Vec) : Datum := ⟨fun p => f₀ p.1 p.2, E₀, B₀⟩

/-- The frozen solution of reader B's triple (uncurrying). -/
def solOf (f : ℝ → Vec → Vec → ℝ) (E B : ℝ → Vec → Vec) : Solution :=
  ⟨fun p => f p.1 p.2.1 p.2.2, fun p => E p.1 p.2, fun p => B p.1 p.2⟩

/-- Reader B's admissible datum is a frozen admissible datum (they are the same conditions). -/
theorem admissible_of {f₀ : Vec → Vec → ℝ} {E₀ B₀ : Vec → Vec} (hd : ReaderB.Vlasov.Datum f₀ E₀ B₀) :
    Admissible (datumOf f₀ E₀ B₀) := by
  have hE := smooth_diff hd.E_smooth
  have hB := smooth_diff hd.B_smooth
  refine ⟨hd.f_smooth, hd.f_cpt, fun z => hd.f_nonneg z.1 z.2, ⟨hd.E_smooth, hd.E_bdd⟩,
    ⟨hd.B_smooth, hd.B_bdd⟩, hd.E_L2, hd.B_L2, fun x => ?_, fun x => ?_⟩
  · exact (divB_eq (hE x)).symm.trans (hd.divE x)
  · exact (divB_eq (hB x)).symm.trans (hd.divB x)

/-- Existence direction: a frozen classical solution is a reader-B global classical solution. -/
theorem globalSol_of {f₀ : Vec → Vec → ℝ} {E₀ B₀ : Vec → Vec} {s : Solution}
    (hs : Classical (datumOf f₀ E₀ B₀) s) :
    ReaderB.Vlasov.GlobalSol f₀ E₀ B₀ (fun t x v => s.f (t, x, v)) (fun t x => s.E (t, x))
      (fun t x => s.B (t, x)) := by
  obtain ⟨hf1, hE1, hB1, -, hEL, hBL, hcpt, heq, hi1, hi2, hi3⟩ := hs
  refine
    { f_C1 := by rw [set_P]; exact hf1
      E_C1 := by rw [set_F]; exact hE1
      B_C1 := by rw [set_F]; exact hB1
      vlasov := fun t ht x v =>
        (vlasov_bridge s.f t (s.E (t, x)) (s.B (t, x)) x v _).trans ((heq t ht).1 x v)
      ampere := fun t ht x => ?_
      faraday := fun t ht x => ?_
      gaussE := fun t ht x => ?_
      gaussB := fun t ht x => ?_
      E_L2 := fun t ht => tcl2_memLp hEL ht
      B_L2 := fun t ht => tcl2_memLp hBL ht
      E_cont := fun t₀ ht₀ => tcl2_tendsto hEL ht₀
      B_cont := fun t₀ ht₀ => tcl2_tendsto hBL ht₀
      supp_cpt := fun a b hab => ?_
      init_f := fun x v => hi1 (x, v)
      init_E := hi2
      init_B := hi3 }
  · show _ - ReaderB.Vlasov.curl (fun y => s.B (t, y)) x = _
    rw [curlB_eq (fieldSlice_diff hB1 ht x)]; exact (heq t ht).2.1 x
  · show _ + ReaderB.Vlasov.curl (fun y => s.E (t, y)) x = _
    rw [curlB_eq (fieldSlice_diff hE1 ht x)]; exact (heq t ht).2.2.1 x
  · show ReaderB.Vlasov.div (fun y => s.E (t, y)) x = _
    rw [divB_eq (fieldSlice_diff hE1 ht x)]; exact (heq t ht).2.2.2.1 x
  · show ReaderB.Vlasov.div (fun y => s.B (t, y)) x = _
    rw [divB_eq (fieldSlice_diff hB1 ht x)]; exact (heq t ht).2.2.2.2 x
  · by_cases h : a ≤ b
    · have ha : (0 : ℝ) ≤ a := hab ⟨le_rfl, h⟩
      obtain ⟨K, hK, hKs⟩ := hcpt b (ha.trans h)
      exact ⟨K, hK, fun t ht x v hne =>
        hKs t ⟨ha.trans ht.1, ht.2⟩ (subset_tsupport (fun z => s.f (t, z)) hne)⟩
    · exact ⟨∅, isCompact_empty, fun t ht => absurd (ht.1.trans ht.2) h⟩

/-- Uniqueness direction: a reader-B global classical solution that is nonnegative for `t ≥ 0`
is a frozen classical solution. -/
theorem classical_of {f₀ : Vec → Vec → ℝ} {E₀ B₀ : Vec → Vec} {f : ℝ → Vec → Vec → ℝ}
    {E B : ℝ → Vec → Vec} (h : ReaderB.Vlasov.GlobalSol f₀ E₀ B₀ f E B)
    (hpos : ∀ t, 0 ≤ t → ∀ x v, 0 ≤ f t x v) :
    Classical (datumOf f₀ E₀ B₀) (solOf f E B) := by
  have hE1 : ContDiffOn ℝ 1 (solOf f E B).E fieldHalfSpace := by rw [← set_F]; exact h.E_C1
  have hB1 : ContDiffOn ℝ 1 (solOf f E B).B fieldHalfSpace := by rw [← set_F]; exact h.B_C1
  refine ⟨by rw [← set_P]; exact h.f_C1, hE1, hB1, fun t ht z => hpos t ht z.1 z.2,
    tcl2_of (fun t ht => h.E_L2 t ht) (fun t₀ ht₀ => h.E_cont t₀ ht₀),
    tcl2_of (fun t ht => h.B_L2 t ht) (fun t₀ ht₀ => h.B_cont t₀ ht₀), fun T hT => ?_,
    fun t ht => ⟨fun x v => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩,
    fun z => h.init_f z.1 z.2, h.init_E, h.init_B⟩
  · obtain ⟨K, hK, hKs⟩ := h.supp_cpt 0 T Icc_subset_Ici_self
    exact ⟨K, hK, fun t ht => closure_minimal (fun z hz => hKs t ht z.1 z.2 hz) hK.isClosed⟩
  · exact (vlasov_bridge (solOf f E B).f t (E t x) (B t x) x v _).symm.trans (h.vlasov t ht x v)
  · have := h.ampere t ht x
    rw [curlB_eq (F := B t) (fieldSlice_diff hB1 ht x)] at this; exact this
  · have := h.faraday t ht x
    rw [curlB_eq (F := E t) (fieldSlice_diff hE1 ht x)] at this; exact this
  · have := h.gaussE t ht x
    rw [divB_eq (F := E t) (fieldSlice_diff hE1 ht x)] at this; exact this
  · have := h.gaussB t ht x
    rw [divB_eq (F := B t) (fieldSlice_diff hB1 ht x)] at this; exact this

end RB

/-- The missing bridge for readers B (uniqueness): reader B's solution class does not require
`f ≥ 0`, the frozen `Classical` does. Positivity is preserved by the Vlasov flow (transport along
characteristics), but that is an ODE argument absent from the frozen statement. -/
def NonnegB : Prop :=
  ∀ (f₀ : Vec → Vec → ℝ) (E₀ B₀ : Vec → Vec) (f : ℝ → Vec → Vec → ℝ) (E B : ℝ → Vec → Vec),
    ReaderB.Vlasov.Datum f₀ E₀ B₀ → ReaderB.Vlasov.GlobalSol f₀ E₀ B₀ f E B →
      ∀ t, 0 ≤ t → ∀ x v, 0 ≤ f t x v

theorem closure_B_existence : type_of% @ReaderB.Vlasov.reading_thm_global_existence := by
  intro f₀ E₀ B₀ hd
  obtain ⟨s, hs, hsm, -⟩ := global_classical_solution _ (RB.admissible_of hd)
  have hg := RB.globalSol_of hs
  refine ⟨fun t x v => s.f (t, x, v), fun t x => s.E (t, x), fun t x => s.B (t, x), hg,
    fun T hT => ?_, fun t ht x => ⟨hg.gaussE t ht x, hg.gaussB t ht x⟩⟩
  obtain ⟨h1, h2, h3⟩ := hsm T hT.le
  obtain ⟨K, hK, hKs⟩ := hs.2.2.2.2.2.2.1 T hT.le
  refine ⟨by rw [slab_P]; exact h1, by rw [slab_F]; exact h2, by rw [slab_F]; exact h3,
    K, hK, fun t ht x v hne => hKs t ht (subset_tsupport (fun z => s.f (t, z)) hne)⟩

theorem closure_B_uniqueness_of_nonneg (hN : NonnegB) :
    type_of% @ReaderB.Vlasov.reading_thm_global_uniqueness := by
  intro f₀ E₀ B₀ hd f f' E B E' B' h h' t ht x
  obtain ⟨s, -, -, hu⟩ := global_classical_solution _ (RB.admissible_of hd)
  have h1 := hu _ (RB.classical_of h (hN _ _ _ _ _ _ hd h))
  have h2 := hu _ (RB.classical_of h' (hN _ _ _ _ _ _ hd h'))
  exact ⟨((h1 t ht).2.1 x).symm.trans ((h2 t ht).2.1 x),
    ((h1 t ht).2.2 x).symm.trans ((h2 t ht).2.2 x),
    fun v => ((h1 t ht).1 (x, v)).symm.trans ((h2 t ht).1 (x, v))⟩

theorem closure_B_abstract_existence_uniqueness_of_nonneg (hN : NonnegB) :
    type_of% @ReaderB.Vlasov.reading_abstract_existence_uniqueness := by
  intro f₀ E₀ B₀ hd
  obtain ⟨f, E, B, hg, -, -⟩ := closure_B_existence f₀ E₀ B₀ hd
  exact ⟨f, E, B, hg, fun f' E' B' h' =>
    closure_B_uniqueness_of_nonneg hN f₀ E₀ B₀ hd f f' E B E' B' hg h'⟩

theorem closure_B_abstract_smooth_of_nonneg (hN : NonnegB) :
    type_of% @ReaderB.Vlasov.reading_abstract_smooth := by
  intro f₀ E₀ B₀ hd f E B h T hT
  obtain ⟨s, -, hsm, hu⟩ := global_classical_solution _ (RB.admissible_of hd)
  have h1 := hu _ (RB.classical_of h (hN _ _ _ _ _ _ hd h))
  obtain ⟨a, b, c⟩ := hsm T hT.le
  refine ⟨?_, ?_, ?_⟩
  · rw [slab_P]; exact a.congr fun p hp => ((h1 p.1 hp.1).1 p.2).symm
  · rw [slab_F]; exact b.congr fun p hp => ((h1 p.1 hp.1).2.1 p.2).symm
  · rw [slab_F]; exact c.congr fun p hp => ((h1 p.1 hp.1).2.2 p.2).symm


/-! ## Readers A and C: the coordinate change `Fin 3 → ℝ` (sup norm) ↔ `EuclideanSpace ℝ (Fin 3)` -/

/-- Readers A and C model `ℝ³` as `Fin 3 → ℝ`; `eL` identifies it with the frozen `Vec`. -/
abbrev V3 := Fin 3 → ℝ
noncomputable def eL : V3 ≃L[ℝ] Vec := (EuclideanSpace.equiv (Fin 3) ℝ).symm

theorem eL_apply (x : V3) (i : Fin 3) : eL x i = x i := rfl
theorem eL_symm_apply (x : Vec) (i : Fin 3) : eL.symm x i = x i := rfl

theorem mp_eL_symm : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
    (volume : Measure Vec) (volume : Measure V3) :=
  EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)

/-- Integrals over `V3` and over `Vec` agree under `eL`. -/
theorem integral_eL {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : V3 → G) :
    ∫ v : Vec, g (eL.symm v) = ∫ v : V3, g v :=
  mp_eL_symm.integral_comp' g

/-- The frozen datum transported from a datum on `V3`. -/
noncomputable def datumT (g : V3 × V3 → ℝ) (E0 B0 : V3 → V3) : Datum :=
  ⟨fun p => g (eL.symm p.1, eL.symm p.2), fun x => eL (E0 (eL.symm x)), fun x => eL (B0 (eL.symm x))⟩

theorem boundedSmooth_T {E0 : V3 → V3} (h : ContDiff ℝ ∞ E0)
    (hb : ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k E0 x‖ ≤ C) :
    BoundedSmooth (fun x => eL (E0 (eL.symm x))) := by
  have hc : ContDiff ℝ ∞ (fun x => eL (E0 (eL.symm x))) :=
    eL.contDiff.comp (h.comp eL.symm.contDiff)
  refine ⟨hc, fun n => ?_⟩
  obtain ⟨C, hC⟩ := hb n
  refine ⟨‖(eL : V3 →L[ℝ] Vec)‖ * C * ∏ _i : Fin n, ‖(eL.symm : Vec →L[ℝ] V3)‖, fun x => ?_⟩
  have h1 : (fun x => eL (E0 (eL.symm x))) = ((eL : V3 →L[ℝ] Vec) ∘ E0) ∘ (eL.symm : Vec →L[ℝ] V3) := rfl
  rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_right (eL.symm : Vec →L[ℝ] V3)
    (f := (eL : V3 →L[ℝ] Vec) ∘ E0) ((eL : V3 →L[ℝ] Vec).contDiff.comp h) x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  gcongr
  refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _ h.contDiffAt (by simp)).trans ?_
  gcongr
  exact hC _

theorem divergence_T {E0 : V3 → V3} (h : Differentiable ℝ E0) (x : Vec) :
    divergence (fun x => eL (E0 (eL.symm x))) x =
      ∑ i : Fin 3, fderiv ℝ E0 (eL.symm x) (Pi.single i 1) i := by
  unfold divergence spatialPartial
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : HasFDerivAt (fun y => eL (E0 (eL.symm y)) i)
      (((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).comp (eL : V3 →L[ℝ] Vec)).comp
        ((fderiv ℝ E0 (eL.symm x)).comp (eL.symm : Vec →L[ℝ] V3))) x :=
    ((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).comp (eL : V3 →L[ℝ] Vec)).hasFDerivAt.comp x
      ((h (eL.symm x)).hasFDerivAt.comp x eL.symm.hasFDerivAt)
  rw [hd.fderiv]; rfl

/-- The data bridge for readers A and C: their admissibility conditions on `V3` give a frozen
admissible datum after the coordinate change. -/
theorem admissible_T {g : V3 × V3 → ℝ} {E0 B0 : V3 → V3} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (hpos : ∀ z, 0 ≤ g z) (hE : ContDiff ℝ ∞ E0)
    (hB : ContDiff ℝ ∞ B0) (hEb : ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k E0 x‖ ≤ C)
    (hBb : ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k B0 x‖ ≤ C)
    (hEL : MemLp E0 2 volume) (hBL : MemLp B0 2 volume)
    (hgE : ∀ x, ∑ i : Fin 3, fderiv ℝ E0 x (Pi.single i 1) i = ∫ v, g (x, v))
    (hgB : ∀ x, ∑ i : Fin 3, fderiv ℝ B0 x (Pi.single i 1) i = 0) :
    Admissible (datumT g E0 B0) := by
  have hdE : Differentiable ℝ E0 := by
    first
    | exact hE.differentiable (by simp)
    | exact hE.differentiable (by decide)
  have hdB : Differentiable ℝ B0 := by
    first
    | exact hB.differentiable (by simp)
    | exact hB.differentiable (by decide)
  have mpo : MeasurePreserving (fun x : Vec => eL.symm x) volume volume := mp_eL_symm
  refine ⟨hg.comp ((eL.symm.contDiff.comp contDiff_fst).prodMk (eL.symm.contDiff.comp contDiff_snd)),
    hgc.comp_isClosedEmbedding
      (eL.symm.toHomeomorph.prodCongr eL.symm.toHomeomorph).isClosedEmbedding,
    fun z => hpos _, boundedSmooth_T hE hEb, boundedSmooth_T hB hBb,
    (eL : V3 →L[ℝ] Vec).comp_memLp' (hEL.comp_measurePreserving mpo),
    (eL : V3 →L[ℝ] Vec).comp_memLp' (hBL.comp_measurePreserving mpo), fun x => ?_, fun x => ?_⟩
  · show divergence (fun x => eL (E0 (eL.symm x))) x = rho (fun p => g (eL.symm p.1, eL.symm p.2)) x
    rw [divergence_T hdE, hgE]
    exact (integral_eL (fun v => g (eL.symm x, v))).symm
  · show divergence (fun x => eL (B0 (eL.symm x))) x = 0
    rw [divergence_T hdB, hgB]


/-- Transport of a frozen solution to readers A and C (coordinates `V3`). -/
noncomputable def fT (s : Solution) : ℝ × V3 × V3 → ℝ := fun p => s.f (p.1, eL p.2.1, eL p.2.2)
noncomputable def ET (F : Field) : ℝ × V3 → V3 := fun p => eL.symm (F (p.1, eL p.2))
/-- Transport of a reader-A/C triple back to a frozen solution. -/
noncomputable def solT (f : ℝ × V3 × V3 → ℝ) (E B : ℝ × V3 → V3) : Solution :=
  ⟨fun p => f (p.1, eL.symm p.2.1, eL.symm p.2.2), fun p => eL (E (p.1, eL.symm p.2)),
    fun p => eL (B (p.1, eL.symm p.2))⟩

theorem fT_smooth {s : Solution} (hsm : SmoothOnFiniteHorizons s) {T : ℝ} (hT : 0 ≤ T)
    {S : Set (ℝ × V3 × V3)} (hS : ∀ p ∈ S, p.1 ∈ Icc 0 T) : ContDiffOn ℝ ∞ (fT s) S := by
  have hP : ContDiff ℝ ∞ (fun p : ℝ × V3 × V3 => (p.1, eL p.2.1, eL p.2.2)) :=
    contDiff_fst.prodMk ((eL.contDiff.comp (contDiff_fst.comp contDiff_snd)).prodMk
      (eL.contDiff.comp (contDiff_snd.comp contDiff_snd)))
  exact (hsm T hT).1.comp hP.contDiffOn fun p hp => hS p hp

theorem ET_smooth {F : Field} {T : ℝ} (hF : ContDiffOn ℝ ∞ F (fieldSlab T))
    {S : Set (ℝ × V3)} (hS : ∀ p ∈ S, p.1 ∈ Icc 0 T) : ContDiffOn ℝ ∞ (ET F) S := by
  have hQ : ContDiff ℝ ∞ (fun p : ℝ × V3 => (p.1, eL p.2)) :=
    contDiff_fst.prodMk (eL.contDiff.comp contDiff_snd)
  exact eL.symm.contDiff.comp_contDiffOn (hF.comp hQ.contDiffOn fun p hp => hS p hp)

theorem fT_support {s : Solution} (hs : CompactOnFiniteHorizons s) {T : ℝ} (hT : 0 ≤ T) :
    ∃ K : Set (V3 × V3), IsCompact K ∧ ∀ t ∈ Icc 0 T, ∀ x v, fT s (t, x, v) ≠ 0 → (x, v) ∈ K := by
  obtain ⟨K, hK, hKs⟩ := hs T hT
  refine ⟨(fun z : Phase => (eL.symm z.1, eL.symm z.2)) '' K,
    hK.image (by fun_prop), fun t ht x v hne => ⟨(eL x, eL v), ?_, by simp⟩⟩
  exact hKs t ht (subset_tsupport (fun z => s.f (t, z)) hne)

/-! ### Reader A -/

/-- Missing bridge A1 (existence direction): the coordinate transport of a frozen classical
solution is a reader-A global solution (derivatives `fderivWithin` on the slabs `[0,T) × ℝ³`
vs the frozen one-sided time derivative and full spatial `fderiv`; integrals over `V3` vs `Vec`;
`L²` continuity in the sup norm vs the Euclidean norm), with the constraints in `divx` form. -/
def TransportA_exist : Prop :=
  ∀ (f0 : V3 × V3 → ℝ) (E0 B0 : V3 → V3) (s : Solution), Classical (datumT f0 E0 B0) s →
    ReaderA.Vlasov.IsGlobalSolution f0 E0 B0 (fT s) (ET s.E) (ET s.B) ∧
      ∀ t, 0 ≤ t → ∀ x, ReaderA.Vlasov.divx (ET s.E) t x = ReaderA.Vlasov.rho (fT s) t x ∧
        ReaderA.Vlasov.divx (ET s.B) t x = 0

/-- Missing bridge A2 (uniqueness direction): a reader-A global solution that is nonnegative
for `t ≥ 0` transports back to a frozen classical solution. -/
def TransportA_back : Prop :=
  ∀ (f0 : V3 × V3 → ℝ) (E0 B0 : V3 → V3) (f : ℝ × V3 × V3 → ℝ) (E B : ℝ × V3 → V3),
    ReaderA.Vlasov.IsGlobalSolution f0 E0 B0 f E B → (∀ t, 0 ≤ t → ∀ x v, 0 ≤ f (t, x, v)) →
      Classical (datumT f0 E0 B0) (solT f E B)

/-- Missing fact A3 (reader A's class has no sign condition; the frozen `Classical` has `f ≥ 0`):
positivity is propagated by the Vlasov flow. -/
def NonnegA : Prop :=
  ∀ (f0 : V3 × V3 → ℝ) (E0 B0 : V3 → V3) (f : ℝ × V3 × V3 → ℝ) (E B : ℝ × V3 → V3),
    ReaderA.Vlasov.IsAdmissible f0 E0 B0 → ReaderA.Vlasov.IsGlobalSolution f0 E0 B0 f E B →
      ∀ t, 0 ≤ t → ∀ x v, 0 ≤ f (t, x, v)

theorem admissible_A {f0 : V3 × V3 → ℝ} {E0 B0 : V3 → V3}
    (hd : ReaderA.Vlasov.IsAdmissible f0 E0 B0) : Admissible (datumT f0 E0 B0) :=
  admissible_T hd.f0_smooth hd.f0_compact hd.f0_nonneg hd.E0_smooth hd.B0_smooth hd.E0_bdd
    hd.B0_bdd hd.E0_L2 hd.B0_L2 hd.gaussE hd.gaussB

theorem agree_A {f0 : V3 × V3 → ℝ} {E0 B0 : V3 → V3} (hd : ReaderA.Vlasov.IsAdmissible f0 E0 B0)
    (hX : TransportA_back) (hN : NonnegA) {s : Solution}
    (hu : ∀ s' : Solution, Classical (datumT f0 E0 B0) s' → SameNonnegativeTime s s')
    (f' : ℝ × V3 × V3 → ℝ) (E' B' : ℝ × V3 → V3)
    (h' : ReaderA.Vlasov.IsGlobalSolution f0 E0 B0 f' E' B') :
    ReaderA.Vlasov.AgreeForward (fT s) (ET s.E) (ET s.B) f' E' B' := by
  have h1 := hu _ (hX f0 E0 B0 f' E' B' h' (hN f0 E0 B0 f' E' B' hd h'))
  intro t ht
  refine ⟨fun x v => ?_, fun x => ⟨?_, ?_⟩⟩
  · simpa [fT, solT] using (h1 t ht).1 (eL x, eL v)
  · simpa [ET, solT] using congrArg eL.symm ((h1 t ht).2.1 (eL x))
  · simpa [ET, solT] using congrArg eL.symm ((h1 t ht).2.2 (eL x))

theorem closure_A_thm_global_of (hE : TransportA_exist) (hX : TransportA_back) (hN : NonnegA) :
    type_of% @ReaderA.Vlasov.reading_thm_global := by
  intro f0 E0 B0 hd
  obtain ⟨s, hs, hsm, hu⟩ := global_classical_solution _ (admissible_A hd)
  obtain ⟨hg, hdiv⟩ := hE f0 E0 B0 s hs
  refine ⟨fT s, ET s.E, ET s.B, hg, agree_A hd hX hN hu, fun T hT => ⟨?_, ?_, ?_, ?_⟩, hdiv⟩
  · exact fT_smooth hsm hT.le fun p hp => hp.1
  · exact ET_smooth (hsm T hT.le).2.1 fun p hp => hp.1
  · exact ET_smooth (hsm T hT.le).2.2 fun p hp => hp.1
  · exact fT_support hs.2.2.2.2.2.2.1 hT.le

theorem closure_A_abstract_of (hE : TransportA_exist) (hX : TransportA_back) (hN : NonnegA) :
    type_of% @ReaderA.Vlasov.reading_abstract_vlasov := by
  intro f0 E0 B0 hd
  obtain ⟨f, E, B, hg, hu, hsm, -⟩ := closure_A_thm_global_of hE hX hN f0 E0 B0 hd
  exact ⟨f, E, B, hg, hu, fun T hT => ⟨(hsm T hT).1, (hsm T hT).2.1, (hsm T hT).2.2.1⟩⟩

/-! ### Reader C -/

/-- Missing bridge C1 (existence direction): the coordinate transport of a frozen classical
solution is a reader-C classical solution on `[0, ∞)` (all derivatives `fderivWithin` on
`{t ≥ 0}` in `V3` coordinates, componentwise Maxwell equations, integrability of the `v`
slices, `L²` continuity as `∫ ‖·‖² → 0` in the sup norm). -/
def TransportC_exist : Prop :=
  ∀ (f0 : V3 → V3 → ℝ) (E0 B0 : V3 → V3) (s : Solution),
    Classical (datumT (fun p => f0 p.1 p.2) E0 B0) s →
      ReaderC.IsClassical (Set.Ici 0) f0 E0 B0 (fT s) (ET s.E) (ET s.B)

/-- Reader C's uniqueness conjunct: uniqueness among classical solutions on finite intervals
`[0, T₁)`, `[0, T₂)` (local uniqueness). The frozen theorem asserts uniqueness only among global
classical solutions; no frozen statement covers this. -/
def LocalUniquenessC : Prop :=
  ∀ (f0 : V3 → V3 → ℝ) (E0 B0 : V3 → V3), ReaderC.SmoothAdmissible f0 E0 B0 →
    ∀ (T1 T2 : ℝ) (f1 f2 : ℝ × V3 × V3 → ℝ) (E1 E2 B1 B2 : ℝ × V3 → V3),
      ReaderC.IsClassical (Set.Ico 0 T1) f0 E0 B0 f1 E1 B1 →
      ReaderC.IsClassical (Set.Ico 0 T2) f0 E0 B0 f2 E2 B2 →
      ∀ t ∈ Set.Ico 0 T1 ∩ Set.Ico 0 T2,
        (∀ x v, f1 (t, x, v) = f2 (t, x, v)) ∧
        (∀ x, E1 (t, x) = E2 (t, x)) ∧ (∀ x, B1 (t, x) = B2 (t, x))

theorem admissible_C {f0 : V3 → V3 → ℝ} {E0 B0 : V3 → V3} (hd : ReaderC.SmoothAdmissible f0 E0 B0) :
    Admissible (datumT (fun p => f0 p.1 p.2) E0 B0) :=
  admissible_T hd.f0_cd hd.f0_cs (fun z => hd.f0_nonneg z.1 z.2) hd.E0_cd hd.B0_cd hd.E0_bdd
    hd.B0_bdd hd.E0_L2 hd.B0_L2 hd.div_E0 hd.div_B0

/-- The existence half of reader C's theorem, modulo the coordinate transport C1. -/
theorem closure_C_existence_of (hE : TransportC_exist) (f0 : V3 → V3 → ℝ) (E0 B0 : V3 → V3)
    (hd : ReaderC.SmoothAdmissible f0 E0 B0) :
    ∃ (f : ℝ × V3 × V3 → ℝ) (E B : ℝ × V3 → V3),
      ReaderC.IsClassical (Set.Ici 0) f0 E0 B0 f E B ∧
      ∀ T : ℝ, 0 ≤ T →
        ContDiffOn ℝ ∞ f (ReaderC.DomP (Set.Icc 0 T)) ∧
        ContDiffOn ℝ ∞ E (ReaderC.DomX (Set.Icc 0 T)) ∧
        ContDiffOn ℝ ∞ B (ReaderC.DomX (Set.Icc 0 T)) ∧
        ∃ K : Set (V3 × V3), IsCompact K ∧
          ∀ t ∈ Set.Icc 0 T, ∀ x v, f (t, x, v) ≠ 0 → (x, v) ∈ K := by
  obtain ⟨s, hs, hsm, -⟩ := global_classical_solution _ (admissible_C hd)
  refine ⟨fT s, ET s.E, ET s.B, hE f0 E0 B0 s hs, fun T hT => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact fT_smooth hsm hT fun p hp => hp
  · exact ET_smooth (hsm T hT).2.1 fun p hp => hp
  · exact ET_smooth (hsm T hT).2.2 fun p hp => hp
  · exact fT_support hs.2.2.2.2.2.2.1 hT

theorem closure_C_thm_global_of (hE : TransportC_exist) (hL : LocalUniquenessC) :
    type_of% @ReaderC.reading_thm_global := by
  intro f0 E0 B0 hd
  exact ⟨closure_C_existence_of hE f0 E0 B0 hd, hL f0 E0 B0 hd⟩

end VlasovClosure

#print axioms VlasovClosure.zero_datum_admissible
#print axioms VlasovClosure.zero_classical
#print axioms VlasovClosure.zero_datum_solution_zero
#print axioms VlasovClosure.rho_integrable
#print axioms VlasovClosure.current_integrable
#print axioms VlasovClosure.admissible_rho_genuine
#print axioms VlasovClosure.closure_B_existence
#print axioms VlasovClosure.closure_B_uniqueness_of_nonneg
#print axioms VlasovClosure.closure_B_abstract_existence_uniqueness_of_nonneg
#print axioms VlasovClosure.closure_B_abstract_smooth_of_nonneg
#print axioms VlasovClosure.admissible_A
#print axioms VlasovClosure.closure_A_thm_global_of
#print axioms VlasovClosure.closure_A_abstract_of
#print axioms VlasovClosure.admissible_C
#print axioms VlasovClosure.closure_C_existence_of
#print axioms VlasovClosure.closure_C_thm_global_of
