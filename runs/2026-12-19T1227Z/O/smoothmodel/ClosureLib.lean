import Readings.smoothmodel
import OAI.Dynamics.SmoothObstruction.Main

/-! Run 2026-12-19T1227Z: verbatim copy of `runs/2026-12-03T0028Z/O/smoothmodel/closure/Closure.lean`
(module `Closure.SmoothModel`) with the comparator challenge import replaced by OpenAI's library, whose
declarations of the same names the replay's declaration comparison found identical; so its bridges
(`zeroA`, `zeroB`, `stdA_of_oai`, `modelA_to_oai`, ...) can be used next to the library's word hierarchy
(`Closure.SmoothZero`). Nothing else is changed. -/

/-!
# Closure of the `smoothmodel` readings against `OAI.SmoothObstruction.main` (scope document 152)

Frozen statement: `OAI.SmoothObstruction.main`: there is a probability space `(X, μ)`, standard
nonatomic in the mod-null sense, and `T : X ≃ᵐ X` ergodic with **finite** KS entropy and no smooth
positive-volume model (compact Hausdorff second-countable `C^∞` manifold, boundaryless of any
dimension `d ≥ 0` or with boundary of any dimension `d ≥ 1`, smooth positive chart densities,
`C^∞` diffeomorphism, conjugacy on invariant conull sets).

All three readers read Theorem 1.1 with **zero** entropy. Scope document 152 says so outright:
"The linked statement gives finite entropy; the paper's stronger zero-entropy conclusion is
outside this statement." So no reading follows from the frozen theorem: the zero-entropy conjunct
is a DISCLOSED gap ("no frozen statement"). It is stated below as the named Prop
`ZeroEntropyStrengthening` (the frozen theorem with `FiniteKSEntropy` replaced by `ZeroKSRates`,
"every `blockEntropy μ T P n / n → 0`", in the frozen vocabulary), proved to imply the frozen
theorem (`main_of_zeroEntropyStrengthening`), and every reading is proved modulo it; every other
conjunct of readers A and B is proved from the frozen theorem alone.

## Links (reader theorem → frozen theorem / gap)

* `ReaderA.reading_main` → `closure_A_reading_main` (modulo `ZeroEntropyStrengthening`).
  Unconditional part: `closure_A_main_withoutEntropy` (the reading minus `ZeroKSEntropy`) from
  `OAI.SmoothObstruction.main`. Bridges: `stdA_of_oai` (frozen `StandardNonatomic`, an `≃ᵐ` of
  conull subtypes onto `Icc 0 1` with `comap` measures, → A's global maps into `ℝ` with
  `volume.restrict (Icc 0 1)`), `zeroA` (zero rates → A's `Tendsto`, via labels of the
  partition), `modelA_to_oai` (A's model → frozen `HasModelWith`: density via `density_bridge`,
  conjugacy via `conj_of_data`, second countability from compactness).
  Status: open (c), disclosed; everything but the entropy clause closed.
* `ReaderA.reading_main_value` → `closure_A_reading_main_value` (modulo the same Prop; `zeroA_value`
  gives A's `ksEntropy μ T = 0`). Status: as above.
* `ReaderB.readingMain` → `closure_B_readingMain` (modulo `ZeroEntropyStrengthening`);
  unconditional part `closure_B_readingMain_withoutEntropy`. Bridges `stdB_of_oai`, `zeroB` (B's
  real `⨅` is `≤ 0` whether or not bounded below), `modelB_to_oai`. Status: open (c), disclosed.
* `ReaderC.reading_thm_1_1` → `closure_C_reading_thm_1_1`, modulo `ZeroEntropyStrengtheningStd`
  (missing facts 1 + 2) and `ModelBridgeC` (missing fact 3). Unconditional part
  `closure_C_partial` (probability, `NoAtoms` via `noAtoms_of_oai`, measure preservation,
  ergodicity; the no-model clauses modulo `ModelBridgeC`). Entropy bridge `zeroC` (C's `limsup` in
  `ℝ≥0∞` is `0`) is proved. Status: open (c):
  - zero entropy: disclosed (as above);
  - `StandardBorelSpace X`: reader C's standardness constrains the σ-algebra of `X` itself; the
    frozen mod-null isomorphism does not give it (UNDISCLOSED by 152, but a convention difference:
    the frozen definition is the source's own "isomorphic mod null sets to `[0,1]`"; the missing
    bridge is transporting the system to a standard Borel model, not a mathematical gap);
  - reader C's model class lacks `T2Space M`: compact NON-Hausdorff manifolds are models for C,
    not for the frozen statement; reader C's no-model clause is in that respect strictly stronger
    in scope than the frozen one (undisclosed by 152: it says "compact finite-dimensional
    manifold", where Hausdorff is the usual convention, so this is a reader-side extension);
  - reader C's density is a Bochner integral over atlas charts; the bridge to the frozen
    `Measure.map`/`withDensity` form needs integrability of `f` from finiteness of `ν`
    (exhaustion by `{f ≤ m}` + monotone convergence): true, not formalized in the time box.

## Degeneracy checks

* The frozen model class is non-empty (`frozen_hasModel_example`, the one-point system in
  dimension 0), so `¬ HasSmoothPositiveVolumeModel` is not free. Positive-dimensional
  non-emptiness (e.g. a circle rotation) is not proved.
* The readers' entropy definitions are not degenerate in the direction that matters: all three
  are derived from (and so at least as strong as being implied by) "every partition entropy rate
  tends to `0`"; A's and C's use `negMulLog`/`logb` with `0 log 0 = 0`, B's real `⨅` is bounded
  below by `0`, so its junk value `0` is never reached.
* The readers' model definitions (A, B) imply the frozen one (`modelA_to_oai`, `modelB_to_oai`), so
  their no-model clauses are implied by the frozen one: nothing is lost for A and B there.

No `sorry`, `axiom` or `native_decide`; `sorryAx` in `#print axioms` comes only from the frozen
`OAI.SmoothObstruction.main` (whose proof the replay supplies).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal Manifold ContDiff

namespace SmoothmodelClosure

open OAI.SmoothObstruction

/-! ## Entropy bridges -/

/-- Zero entropy written in the frozen statement's own vocabulary: every finite-partition
entropy rate (`blockEntropy / n`) tends to `0`. -/
def ZeroKSRates {X : Type} [MeasurableSpace X] (μ : Measure X) (T : X → X) : Prop :=
  ∀ (q : ℕ) (P : X → Fin (q + 1)), Measurable P →
    Tendsto (fun n : ℕ => blockEntropy μ T P n / (n : ℝ)) atTop (𝓝 0)

theorem finiteKSEntropy_of_zero {X : Type} [MeasurableSpace X] {μ : Measure X} {T : X → X}
    (h : ZeroKSRates μ T) : FiniteKSEntropy μ T :=
  ⟨0, fun q P hP => ⟨0, le_rfl, h q P hP⟩⟩

/-- Zero rates for any finite nonempty label set (not only `Fin (q+1)`). -/
theorem rates_of_label {X : Type} [MeasurableSpace X] {μ : Measure X} {T : X → X}
    (h : ZeroKSRates μ T) {ι : Type*} [Fintype ι] [Nonempty ι] (L : X → ι)
    (hL : ∀ i, MeasurableSet (L ⁻¹' {i})) :
    Tendsto (fun n : ℕ => (∑ w : Fin n → ι,
      entropyTerm ((μ {x | ∀ j : Fin n, L ((T^[j.val]) x) = w j}).toReal)) / (n : ℝ))
      atTop (𝓝 0) := by
  classical
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card ι = q + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos).ne'
  let e : ι ≃ Fin (q + 1) := (Fintype.equivFin ι).trans (finCongr hq)
  have hm : Measurable (fun x => e (L x)) := by
    refine measurable_to_countable' fun i => ?_
    have : (fun x => e (L x)) ⁻¹' {i} = L ⁻¹' {e.symm i} := by
      ext x; simp [Equiv.apply_eq_iff_eq_symm_apply]
    rw [this]; exact hL _
  refine (h q _ hm).congr fun n => ?_
  congr 1
  unfold blockEntropy
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) e.symm) _ _ fun w => ?_
  congr 3
  ext x
  simp [Equiv.apply_eq_iff_eq_symm_apply]

lemma entropyTerm_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ entropyTerm p := by
  unfold entropyTerm
  apply div_nonneg _ (Real.log_nonneg (by norm_num))
  have := mul_nonpos_of_nonneg_of_nonpos h0 (Real.log_nonpos h0 h1)
  linarith

/-! ### Reader A -/

theorem zeroA {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (h : ZeroKSRates μ T) : ReaderA.ZeroKSEntropy μ T := by
  classical
  intro k P hP
  obtain ⟨hmeas, hdisj, hcov⟩ := hP
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure μ
  obtain ⟨x₀⟩ := hX
  have hex : ∀ x, ∃ i, x ∈ P i := fun x => mem_iUnion.1 (hcov ▸ mem_univ x)
  have : Nonempty (Fin k) := ⟨(hex x₀).choose⟩
  let L : X → Fin k := fun x => (hex x).choose
  have key : ∀ x i, L x = i ↔ x ∈ P i := by
    intro x i
    constructor
    · rintro rfl; exact (hex x).choose_spec
    · intro hi
      by_contra hne
      exact (hdisj hne).ne_of_mem (hex x).choose_spec hi rfl
  have hL : ∀ i, MeasurableSet (L ⁻¹' {i}) := by
    intro i
    have : L ⁻¹' {i} = P i := by ext x; simp [key]
    rw [this]; exact hmeas i
  have h2 := rates_of_label h L hL
  have h3 := (tendsto_add_atTop_iff_nat 1).2 h2
  refine h3.congr fun n => ?_
  unfold ReaderA.joinEntropy ReaderA.joinAtom
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  have hset : (⋂ j : Fin (n + 1), (T^[(j : ℕ)]) ⁻¹' P (w j)) =
      {x | ∀ j : Fin (n + 1), L ((T^[j.val]) x) = w j} := by
    ext x; simp [key]
  rw [hset]
  unfold entropyTerm Real.negMulLog
  ring

theorem zeroA_value {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (h : ZeroKSRates μ T) : ReaderA.ksEntropy μ T = 0 := by
  have hA := zeroA h
  refine le_antisymm ?_ bot_le
  refine iSup_le fun k => iSup_le fun P => iSup_le fun hP => ?_
  have ht := ENNReal.tendsto_ofReal (hA k P hP)
  rw [ENNReal.ofReal_zero] at ht
  exact ge_of_tendsto' ht fun n => iInf_le _ n

/-! ### Reader B -/

theorem zeroB {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (h : ZeroKSRates μ T) : ReaderB.ksEnt T μ = 0 := by
  classical
  refine le_antisymm ?_ bot_le
  refine iSup_le fun k => iSup_le fun P => iSup_le fun hP => ?_
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  have : Nonempty (Fin k) := ⟨P x₀⟩
  have h2 := rates_of_label h P (fun i => hP (measurableSet_singleton i))
  have h3 := (tendsto_add_atTop_iff_nat 1).2 h2
  have h4 : Tendsto (fun n : ℕ => ReaderB.joinEnt T μ P (n + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    refine h3.congr fun n => ?_
    unfold ReaderB.joinEnt
    push_cast
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold entropyTerm Real.negMulLog
    ring
  have hle : ReaderB.partEnt T μ P ≤ 0 := by
    unfold ReaderB.partEnt
    by_cases hb : BddBelow (Set.range fun n : ℕ => ReaderB.joinEnt T μ P (n + 1) / ((n : ℝ) + 1))
    · exact ge_of_tendsto' h4 fun n => ciInf_le hb n
    · rw [Real.iInf_of_not_bddBelow hb]
  rw [ENNReal.ofReal_of_nonpos hle]

/-! ### Reader C -/

theorem zeroC {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (h : ZeroKSRates μ T) : ReaderC.KSEntropy μ T = 0 := by
  classical
  refine le_antisymm ?_ bot_le
  refine iSup_le fun P => iSup_le fun hP => ?_
  obtain ⟨hmeas, hdisj, hcov⟩ := hP
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hex : ∀ x, ∃ A : P, x ∈ (A : Set X) := by
    intro x
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.1 (hcov ▸ mem_univ x)
    exact ⟨⟨A, hA⟩, hxA⟩
  have : Nonempty P := ⟨(hex x₀).choose⟩
  let L : X → P := fun x => (hex x).choose
  have key : ∀ x (A : P), L x = A ↔ x ∈ (A : Set X) := by
    intro x A
    constructor
    · rintro rfl; exact (hex x).choose_spec
    · intro hi
      by_contra hne
      have hne' : ((L x : P) : Set X) ≠ (A : Set X) := fun h => hne (Subtype.ext h)
      exact (hdisj (L x).2 A.2 hne').ne_of_mem (hex x).choose_spec hi rfl
  have hL : ∀ A, MeasurableSet (L ⁻¹' {A}) := by
    intro A
    have : L ⁻¹' {A} = (A : Set X) := by ext x; simp [key]
    rw [this]; exact hmeas _ A.2
  have h2 := rates_of_label h L hL
  have h3 := ENNReal.tendsto_ofReal h2
  rw [ENNReal.ofReal_zero] at h3
  have hterm : ∀ n : ℕ, ReaderC.jointEntropy μ T P n = ENNReal.ofReal (∑ w : Fin n → P,
      entropyTerm ((μ {x | ∀ j : Fin n, L ((T^[j.val]) x) = w j}).toReal)) := by
    intro n
    unfold ReaderC.jointEntropy
    rw [ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun w _ => ?_
      have hset : (⋂ j : Fin n, (T^[(j : ℕ)]) ⁻¹' ((w j : P) : Set X)) =
          {x | ∀ j : Fin n, L ((T^[j.val]) x) = w j} := by
        ext x; simp [key]
      rw [hset, measureReal_def]
      congr 1
      unfold entropyTerm
      rw [Real.logb]
      ring
    · intro w _
      exact entropyTerm_nonneg ENNReal.toReal_nonneg
        (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
  have h5 : Tendsto (fun n : ℕ => ((n : ℝ≥0∞))⁻¹ * ReaderC.jointEntropy μ T P n) atTop (𝓝 0) := by
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hterm n, ENNReal.ofReal_div_of_pos hnpos, ENNReal.ofReal_natCast, div_eq_mul_inv,
      mul_comm]
  rw [h5.limsup_eq]

/-! ## Standard-space bridges -/

lemma volume_unit_singleton (p : unitInterval) : (volume : Measure unitInterval) {p} = 0 := by
  show (volume.comap (Subtype.val : unitInterval → ℝ)) {p} = 0
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, image_singleton]
  exact Real.volume_singleton

/-- The frozen `StandardNonatomic` (an `≃ᵐ` between conull subtypes) gives reader B's form
(global measurable maps between `X` and `unitInterval`). -/
theorem stdB_of_oai {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (h : StandardNonatomic μ) : ReaderB.StdNonatomic μ := by
  classical
  obtain ⟨A, B, hA, hB, hAc, hBc, e, he⟩ := h
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  let f : X → unitInterval := fun x => if hx : x ∈ A then ((e ⟨x, hx⟩ : B) : unitInterval) else 0
  let g : unitInterval → X := fun y => if hy : y ∈ B then ((e.symm ⟨y, hy⟩ : A) : X) else x₀
  have hf : Measurable f :=
    Measurable.dite (measurable_subtype_coe.comp e.measurable) measurable_const hA
  have hg : Measurable g :=
    Measurable.dite (measurable_subtype_coe.comp e.symm.measurable) measurable_const hB
  have hfA : ∀ x (hx : x ∈ A), f x = ((e ⟨x, hx⟩ : B) : unitInterval) := by
    intro x hx; simp [f, hx]
  have hgB : ∀ y (hy : y ∈ B), g y = ((e.symm ⟨y, hy⟩ : A) : X) := by
    intro y hy; simp [g, hy]
  have hmf : MapsTo f A B := fun x hx => by rw [hfA x hx]; exact (e ⟨x, hx⟩).2
  have hmg : MapsTo g B A := fun y hy => by rw [hgB y hy]; exact (e.symm ⟨y, hy⟩).2
  have hl : LeftInvOn g f A := by
    intro x hx
    rw [hfA x hx, hgB _ (e ⟨x, hx⟩).2]
    simp
  have hr : RightInvOn g f B := by
    intro y hy
    rw [hgB y hy, hfA _ (e.symm ⟨y, hy⟩).2]
    simp
  have embA := MeasurableEmbedding.subtype_coe hA
  have embB := MeasurableEmbedding.subtype_coe hB
  refine ⟨inferInstance, A, B, f, g, hA, hB, hAc, hBc, hf, hg, hmf, hmg, hl, hr, ?_, ?_⟩
  · ext s hs
    rw [Measure.map_apply hf hs, ← measure_inter_conull (s := f ⁻¹' s) hAc]
    have hset : f ⁻¹' s ∩ A = Subtype.val '' (e ⁻¹' (Subtype.val ⁻¹' s)) := by
      ext x
      constructor
      · rintro ⟨hxs, hxA⟩
        refine ⟨⟨x, hxA⟩, ?_, rfl⟩
        simp only [mem_preimage]
        rw [← hfA x hxA]; exact hxs
      · rintro ⟨⟨x, hxA⟩, hx, rfl⟩
        refine ⟨?_, hxA⟩
        simp only [mem_preimage] at hx ⊢
        rw [hfA x hxA]; exact hx
    rw [hset, ← embA.comap_apply, ← Measure.map_apply e.measurable
      (measurable_subtype_coe hs), he.map_eq, embB.comap_apply,
      Subtype.image_preimage_coe, inter_comm, measure_inter_conull hBc]
    rfl
  · ext s hs
    rw [Measure.map_apply hg hs]
    change (Measure.comap Subtype.val volume) (g ⁻¹' s) = μ s
    rw [← measure_inter_conull (s := g ⁻¹' s) hBc]
    have hset : g ⁻¹' s ∩ B = Subtype.val '' (e.symm ⁻¹' (Subtype.val ⁻¹' s)) := by
      ext y
      constructor
      · rintro ⟨hys, hyB⟩
        refine ⟨⟨y, hyB⟩, ?_, rfl⟩
        simp only [mem_preimage]
        rw [← hgB y hyB]; exact hys
      · rintro ⟨⟨y, hyB⟩, hy, rfl⟩
        refine ⟨?_, hyB⟩
        simp only [mem_preimage] at hy ⊢
        rw [hgB y hyB]; exact hy
    have he' := he.symm e
    rw [hset, ← embB.comap_apply, ← Measure.map_apply e.symm.measurable
      (measurable_subtype_coe hs), he'.map_eq, embA.comap_apply,
      Subtype.image_preimage_coe, inter_comm, measure_inter_conull hAc]

/-- Reader B's standard form gives reader A's (maps into `ℝ`, target `volume` on `[0,1]`). -/
theorem stdA_of_stdB {X : Type} [MeasurableSpace X] {μ : Measure X}
    (h : ReaderB.StdNonatomic μ) : ReaderA.StandardNonatomic μ := by
  classical
  obtain ⟨hP, A, B, f, g, hA, hB, hAc, hBc, hf, hg, hmf, hmg, hl, hr, hmapf, hmapg⟩ := h
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  let G : ℝ → X := fun y => if hy : y ∈ Icc (0 : ℝ) 1 then g ⟨y, hy⟩ else x₀
  have hG : Measurable G := Measurable.dite hg measurable_const measurableSet_Icc
  have embI := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
  refine ⟨hP, A, Subtype.val '' B, fun x => (f x : ℝ), hA,
    measurableSet_Icc.subtype_image hB, hAc, ?_, measurable_subtype_coe.comp hf,
    fun x hx => ⟨f x, hmf hx, rfl⟩, ⟨G, hG, ?_, ?_, ?_⟩, ?_⟩
  · rw [Measure.restrict_apply' measurableSet_Icc]
    have : (Subtype.val '' B)ᶜ ∩ Icc (0 : ℝ) 1 = Subtype.val '' Bᶜ := by
      ext y
      constructor
      · rintro ⟨hy, hyI⟩
        exact ⟨⟨y, hyI⟩, fun hb => hy ⟨_, hb, rfl⟩, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        refine ⟨?_, b.2⟩
        rintro ⟨b', hb', hbb⟩
        exact hb (Subtype.ext hbb ▸ hb')
    rw [this, ← embI.comap_apply]
    exact hBc
  · rintro y ⟨b, hb, rfl⟩
    simp only [G, b.2, dif_pos]
    exact hmg hb
  · intro x hx
    simp only [G, (f x).2, dif_pos]
    exact hl hx
  · rintro y ⟨b, hb, rfl⟩
    simp only [G, b.2, dif_pos]
    simp [hr hb]
  · refine ⟨measurable_subtype_coe.comp hf, ?_⟩
    rw [show (fun x => (f x : ℝ)) = Subtype.val ∘ f from rfl,
      ← Measure.map_map measurable_subtype_coe hf, hmapf]
    exact map_comap_subtype_coe measurableSet_Icc _

theorem stdA_of_oai {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (h : StandardNonatomic μ) : ReaderA.StandardNonatomic μ :=
  stdA_of_stdB (stdB_of_oai h)

/-- The frozen standardness gives reader C's probability and no-atoms parts; reader C's
`StandardBorelSpace X` is NOT implied (it constrains the σ-algebra of `X` itself). -/
theorem noAtoms_of_oai {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (h : StandardNonatomic μ) : NoAtoms μ := by
  obtain ⟨_, A, B, f, g, hA, hB, hAc, hBc, hf, hg, -, -, -, -, hmapf, -⟩ := stdB_of_oai h
  refine ⟨fun x => ?_⟩
  refine le_antisymm ?_ bot_le
  calc μ {x} ≤ μ (f ⁻¹' {f x}) := measure_mono (by simp)
    _ = 0 := by
      rw [← Measure.map_apply hf (measurableSet_singleton _), hmapf, volume_unit_singleton]

/-! ## Model bridges -/

instance secondCountable_euclideanHalfSpace (n : ℕ) [NeZero n] :
    SecondCountableTopology (EuclideanHalfSpace n) :=
  inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})

/-- Global measurable maps, mutually inverse on invariant conull measurable sets, give the
frozen `ConullConjugate`. -/
theorem conj_of_data {X M : Type} [MeasurableSpace X] [MeasurableSpace M]
    {μ : Measure X} {ν : Measure M} {T : X → X} {S : M → M} {X₀ : Set X} {M₀ : Set M}
    {F : X → M} {G : M → X} (hX₀ : MeasurableSet X₀) (hM₀ : MeasurableSet M₀)
    (hXc : μ X₀ᶜ = 0) (hMc : ν M₀ᶜ = 0) (hT : T ⁻¹' X₀ = X₀) (hS : S ⁻¹' M₀ = M₀)
    (hF : Measurable F) (hG : Measurable G) (hmF : MapsTo F X₀ M₀) (hmG : MapsTo G M₀ X₀)
    (hl : LeftInvOn G F X₀) (hr : RightInvOn G F M₀) (hmp : μ.map F = ν)
    (hc : ∀ x ∈ X₀, F (T x) = S (F x)) : ConullConjugate μ T ν S := by
  let e : X₀ ≃ᵐ M₀ :=
    { toFun := fun x => ⟨F x, hmF x.2⟩
      invFun := fun y => ⟨G y, hmG y.2⟩
      left_inv := fun x => Subtype.ext (hl x.2)
      right_inv := fun y => Subtype.ext (hr y.2)
      measurable_toFun := (hF.comp measurable_subtype_coe).subtype_mk
      measurable_invFun := (hG.comp measurable_subtype_coe).subtype_mk }
  have embX := MeasurableEmbedding.subtype_coe hX₀
  have embM := MeasurableEmbedding.subtype_coe hM₀
  refine ⟨X₀, M₀, hX₀, hM₀, hXc, hMc, hT, hS, e, ⟨e.measurable, ?_⟩, ?_⟩
  · ext t ht
    rw [Measure.map_apply e.measurable ht, embX.comap_apply, embM.comap_apply]
    have hset : Subtype.val '' (e ⁻¹' t) = F ⁻¹' (Subtype.val '' t) ∩ X₀ := by
      ext x
      constructor
      · rintro ⟨⟨x, hx⟩, hxt, rfl⟩
        exact ⟨⟨_, hxt, rfl⟩, hx⟩
      · rintro ⟨⟨y, hyt, hy⟩, hx⟩
        refine ⟨⟨x, hx⟩, ?_, rfl⟩
        have : e ⟨x, hx⟩ = y := Subtype.ext hy.symm
        simp only [mem_preimage, this]; exact hyt
    rw [hset, measure_inter_conull hXc, ← Measure.map_apply hF (hM₀.subtype_image ht), hmp]
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    show F y = S (F x)
    have : y = T x := hxy.symm
    rw [this, hc x hx]

/-- Measurability of `φ⁻¹ s ∩ source` for the extended chart. -/
lemma measurableSet_chart_preimage {d : ℕ} {H : Type} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
    (x : M) {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    MeasurableSet ((extChartAt I x) ⁻¹' s ∩ (extChartAt I x).source) := by
  have hsrc : MeasurableSet (extChartAt I x).source := (isOpen_extChartAt_source x).measurableSet
  have hc : Continuous ((extChartAt I x).source.restrict (extChartAt I x)) :=
    (continuousOn_extChartAt x).restrict
  have h1 := hsrc.subtype_image (hc.measurable hs)
  have h2 : Subtype.val '' ((extChartAt I x).source.restrict (extChartAt I x) ⁻¹' s) =
      (extChartAt I x).source ∩ (extChartAt I x) ⁻¹' s :=
    Subtype.image_preimage_coe (extChartAt I x).source ((extChartAt I x) ⁻¹' s)
  rwa [h2, inter_comm] at h1

/-- Reader A/B's chartwise density (`ν A = ∫⁻_{φ A} f` for measurable `A ⊆ source`) is the
frozen `Measure.map` form. -/
theorem density_bridge {d : ℕ} {H : Type} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
    (ν : Measure M) (x : M) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : ∀ A : Set M, MeasurableSet A → A ⊆ (extChartAt I x).source →
      ν A = ∫⁻ y in (extChartAt I x) '' A, ENNReal.ofReal (f y)) :
    Measure.map (extChartAt I x) (ν.restrict (extChartAt I x).source) =
      (volume.withDensity (fun y => ENNReal.ofReal (f y))).restrict (extChartAt I x).target := by
  have hsrc : MeasurableSet (extChartAt I x).source := (isOpen_extChartAt_source x).measurableSet
  ext s hs
  rw [Measure.map_apply_of_aemeasurable ((continuousOn_extChartAt x).aemeasurable hsrc) hs,
    Measure.restrict_apply' hsrc, Measure.restrict_apply hs, withDensity_apply',
    h _ (measurableSet_chart_preimage I x hs) inter_subset_right]
  congr 2
  ext y
  constructor
  · rintro ⟨z, ⟨hzs, hzsrc⟩, rfl⟩
    exact ⟨hzs, (extChartAt I x).map_source hzsrc⟩
  · rintro ⟨hys, hyt⟩
    refine ⟨(extChartAt I x).symm y, ⟨?_, (extChartAt I x).map_target hyt⟩,
      (extChartAt I x).right_inv hyt⟩
    show (extChartAt I x) ((extChartAt I x).symm y) ∈ s
    rw [(extChartAt I x).right_inv hyt]; exact hys

theorem modelA_to_oai {d : ℕ} {H : Type} [TopologicalSpace H] [SecondCountableTopology H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H)
    {X : Type} [MeasurableSpace X] {μ : Measure X} {T : X → X}
    (h : ReaderA.HasSmoothModel I μ T) : HasModelWith μ T I := by
  obtain ⟨M, tM, cM, mM, kM, t2M, msM, bM, ν, S, ⟨hprob, hdens⟩, hSmp, X₀, M₀, F,
    ⟨hX₀, hM₀, hXc, hMc, hF, hmF, ⟨G, hG, hmG, hl, hr⟩, hmp⟩, hT, hS, hc⟩ := h
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  refine ⟨M, tM, msM, bM, t2M, inferInstance, kM, cM, mM, ν, hprob, S, fun x => ?_, hSmp,
    conj_of_data hX₀ hM₀ hXc hMc hT hS hF hG hmF hmG hl hr hmp.map_eq hc⟩
  obtain ⟨f, hf1, hf2, hf3⟩ := hdens x
  exact ⟨f, hf1, hf2, density_bridge I ν x f hf3⟩

theorem modelB_to_oai {d : ℕ} {H : Type} [TopologicalSpace H] [SecondCountableTopology H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H)
    {X : Type} [MeasurableSpace X] {μ : Measure X} {T : X → X}
    (h : ReaderB.HasSmoothModel T μ I) : HasModelWith μ T I := by
  obtain ⟨M, tM, t2M, kM, cM, mM, msM, bM, ν, S, F, G, A, B, hprob, hdens, hSmp, hA, hB, hAc,
    hBc, hTA, hSB, hF, hG, hmF, hmG, hl, hr, hmapF, -, hc⟩ := h
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hT : T ⁻¹' A = A := by ext x; exact (hTA x).symm
  have hS : S ⁻¹' B = B := by ext x; exact (hSB x).symm
  refine ⟨M, tM, msM, bM, t2M, inferInstance, kM, cM, mM, ν, hprob, S, fun x => ?_, hSmp,
    conj_of_data hA hB hAc hBc hT hS hF hG hmF hmG hl hr hmapF hc⟩
  obtain ⟨f, hf1, hf2, hf3⟩ := hdens x
  exact ⟨f, hf1, hf2, density_bridge I ν x f hf3⟩

/-! ## The missing facts, as named Props -/

/-- **Missing fact 1** (disclosed by scope document 152: "the paper's stronger zero-entropy
conclusion is outside this statement"): the frozen theorem with `FiniteKSEntropy` replaced by
zero entropy, in the frozen statement's own vocabulary. -/
def ZeroEntropyStrengthening : Prop :=
  ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
    (T : X ≃ᵐ X),
    StandardNonatomic μ ∧ Ergodic T μ ∧ ZeroKSRates μ T ∧ ¬ HasSmoothPositiveVolumeModel μ T

/-- The named fact is a strengthening of the frozen theorem. -/
theorem main_of_zeroEntropyStrengthening (Z : ZeroEntropyStrengthening) :
    type_of% @OAI.SmoothObstruction.main := by
  obtain ⟨X, mX, μ, hμ, T, hstd, herg, hz, hno⟩ := Z
  exact ⟨X, mX, μ, hμ, T, hstd, herg, finiteKSEntropy_of_zero hz, hno⟩

/-! ## Non-vacuity of the frozen model class

If `HasSmoothPositiveVolumeModel` were unsatisfiable, the frozen `¬ HasSmoothPositiveVolumeModel`
would be free. It is satisfiable: the one-point system has a dimension-0 model (a positive-
dimensional example, e.g. a circle rotation, was not attempted in the time box). -/

abbrev E0 := EuclideanSpace ℝ (Fin 0)

lemma E0_eq (x : E0) : x = 0 := by
  have h := (EuclideanSpace.basisFun (Fin 0) ℝ).sum_repr x
  rw [← h]; simp

instance : CompactSpace E0 :=
  ⟨by
    have : (univ : Set E0) = {0} := eq_singleton_iff_unique_mem.2 ⟨mem_univ _, fun x _ => E0_eq x⟩
    rw [this]; exact isCompact_singleton⟩

instance : IsProbabilityMeasure (volume : Measure E0) := by
  constructor
  have h := (EuclideanSpace.basisFun (Fin 0) ℝ).volume_parallelepiped
  have hp : parallelepiped (EuclideanSpace.basisFun (Fin 0) ℝ) = univ :=
    eq_univ_of_forall fun x => by
      rw [E0_eq x]
      exact ⟨0, ⟨le_refl _, fun _ => zero_le_one⟩, by simp⟩
  rwa [hp] at h

/-- The frozen model class is not empty: the one-point system has a model (dimension 0). -/
theorem frozen_hasModel_example :
    HasSmoothPositiveVolumeModel (volume : Measure E0) id := by
  refine Or.inl ⟨0, E0, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, volume, inferInstance, Diffeomorph.refl _ _ _,
    fun x => ⟨fun _ => 1, contDiffOn_const, fun _ _ => one_pos, ?_⟩, ?_, ?_⟩
  · -- Portable across Mathlib versions (run 2026-12-03T0228Z: `simp` alone fails at OpenAI's pin).
    first
    | (simp; done)
    | (rw [extChartAt_model_space_eq_id]; simp [Measure.map_id, withDensity_one]; done)
    | (simp [extChartAt_model_space_eq_id, Measure.map_id, withDensity_one]; done)
  · exact MeasurePreserving.id _
  · refine ⟨univ, univ, MeasurableSet.univ, MeasurableSet.univ, by simp, by simp, rfl, rfl,
      MeasurableEquiv.refl _, MeasurePreserving.id _, ?_⟩
    intro x y hxy
    simpa using hxy.symm

/-! ## Reader A -/

/-- Everything in reader A's `reading_main` except the zero entropy, closed from the frozen theorem. -/
theorem closure_A_main_withoutEntropy :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (T : X ≃ᵐ X),
      ReaderA.StandardNonatomic μ ∧ MeasurePreserving T μ μ ∧ Ergodic T μ ∧
      ∀ d : ℕ,
        ¬ ReaderA.HasSmoothModel (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) μ T ∧
        ¬ ReaderA.HasSmoothModel (modelWithCornersEuclideanHalfSpace (d + 1)) μ T := by
  obtain ⟨X, mX, μ, hμ, T, hstd, herg, -, hno⟩ := OAI.SmoothObstruction.main
  exact ⟨X, mX, μ, T, stdA_of_oai hstd, herg.toMeasurePreserving, herg, fun d =>
    ⟨fun h => hno (Or.inl ⟨d, modelA_to_oai _ h⟩),
     fun h => hno (Or.inr ⟨d + 1, inferInstance, modelA_to_oai _ h⟩)⟩⟩

theorem closure_A_reading_main (Z : ZeroEntropyStrengthening) :
    type_of% @ReaderA.reading_main := by
  obtain ⟨X, mX, μ, hμ, T, hstd, herg, hz, hno⟩ := Z
  exact ⟨X, mX, μ, T, stdA_of_oai hstd, herg.toMeasurePreserving, herg, zeroA hz, fun d =>
    ⟨fun h => hno (Or.inl ⟨d, modelA_to_oai _ h⟩),
     fun h => hno (Or.inr ⟨d + 1, inferInstance, modelA_to_oai _ h⟩)⟩⟩

theorem closure_A_reading_main_value (Z : ZeroEntropyStrengthening) :
    type_of% @ReaderA.reading_main_value := by
  obtain ⟨X, mX, μ, hμ, T, hstd, herg, hz, hno⟩ := Z
  exact ⟨X, mX, μ, T, stdA_of_oai hstd, herg.toMeasurePreserving, herg, zeroA_value hz, fun d =>
    ⟨fun h => hno (Or.inl ⟨d, modelA_to_oai _ h⟩),
     fun h => hno (Or.inr ⟨d + 1, inferInstance, modelA_to_oai _ h⟩)⟩⟩

/-! ## Reader B -/

theorem closure_B_readingMain_withoutEntropy :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (T : X ≃ᵐ X),
      ReaderB.StdNonatomic μ ∧ MeasurePreserving T μ μ ∧ Ergodic T μ ∧
      (∀ d : ℕ, ¬ ReaderB.HasSmoothModel T μ (𝓡 d)) ∧
      (∀ (d : ℕ) [NeZero d], ¬ ReaderB.HasSmoothModel T μ (𝓡∂ d)) := by
  obtain ⟨X, mX, μ, hμ, T, hstd, herg, -, hno⟩ := OAI.SmoothObstruction.main
  exact ⟨X, mX, μ, T, stdB_of_oai hstd, herg.toMeasurePreserving, herg,
    fun d h => hno (Or.inl ⟨d, modelB_to_oai _ h⟩),
    fun d _ h => hno (Or.inr ⟨d, inferInstance, modelB_to_oai _ h⟩)⟩

theorem closure_B_readingMain (Z : ZeroEntropyStrengthening) :
    type_of% @ReaderB.readingMain := by
  obtain ⟨X, mX, μ, hμ, T, hstd, herg, hz, hno⟩ := Z
  exact ⟨X, mX, μ, T, stdB_of_oai hstd, herg.toMeasurePreserving, herg, zeroB hz,
    fun d h => hno (Or.inl ⟨d, modelB_to_oai _ h⟩),
    fun d _ h => hno (Or.inr ⟨d, inferInstance, modelB_to_oai _ h⟩)⟩

/-! ## Reader C -/

/-- **Missing fact 2** (reader C only; no frozen statement): the frozen theorem's witness can be
taken on a measurable space that is itself standard Borel (reader C asks `StandardBorelSpace X`,
which the frozen mod-null isomorphism with `[0,1]` does not give: it says nothing about the
σ-algebra of `X` off a null set). Stated together with missing fact 1. -/
def ZeroEntropyStrengtheningStd : Prop :=
  ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
    (T : X ≃ᵐ X), StandardBorelSpace X ∧
    StandardNonatomic μ ∧ Ergodic T μ ∧ ZeroKSRates μ T ∧ ¬ HasSmoothPositiveVolumeModel μ T

theorem zeroEntropyStrengthening_of_std (Z : ZeroEntropyStrengtheningStd) :
    ZeroEntropyStrengthening := by
  obtain ⟨X, mX, μ, hμ, T, -, h⟩ := Z
  exact ⟨X, mX, μ, hμ, T, h⟩

/-- **Missing fact 3** (reader C only): reader C's model class sits inside the frozen one.
Two things are missing. (i) Reader C's density is chartwise over `atlas H M` with a Bochner
integral, `ν (e.symm '' A) = ofReal (∫ x in I '' A, f x)`; turning it into the frozen
`Measure.map (extChartAt I x) (ν.restrict source) = (volume.withDensity f).restrict target`
needs `IntegrableOn f (I '' A)` (else the Bochner integral is the junk value `0`), which follows
from `ν` finite by exhausting `I '' A` with the sets where `f ≤ m`, plus monotone convergence:
true, not proved here (time box). (ii) Reader C does not ask `T2Space M`: its class contains
compact NON-Hausdorff smooth manifolds, which the frozen `HasModelWith` (with `T2Space M`)
excludes. For those, the frozen theorem says nothing, and the conclusion of this Prop (a
Hausdorff model) may well be false; if so, reader C's no-model clause is strictly stronger than
the frozen one in scope. -/
def ModelBridgeC : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (T : X ≃ᵐ X) (n : ℕ),
    (ReaderC.HasSmoothPosVolModel (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) X μ T →
      HasSmoothPositiveVolumeModel μ T) ∧
    (ReaderC.HasSmoothPosVolModel (modelWithCornersEuclideanHalfSpace (n + 1)) X μ T →
      HasSmoothPositiveVolumeModel μ T)

/-- Reader C's `reading_thm_1_1`, modulo missing facts 1+2 and 3. -/
theorem closure_C_reading_thm_1_1 (Z : ZeroEntropyStrengtheningStd) (MB : ModelBridgeC) :
    type_of% @ReaderC.reading_thm_1_1 := by
  obtain ⟨X, mX, μ, hμ, T, hsb, hstd, herg, hz, hno⟩ := Z
  exact ⟨X, mX, μ, T, ⟨hsb, hμ, noAtoms_of_oai hstd⟩, herg.toMeasurePreserving, herg, zeroC hz,
    fun n h => hno ((MB X μ T n).1 h), fun n h => hno ((MB X μ T n).2 h)⟩

/-- What of reader C follows from the frozen theorem alone: probability, no atoms, measure
preservation, ergodicity, and the no-model clauses modulo the model bridge. -/
theorem closure_C_partial :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (T : X ≃ᵐ X),
      IsProbabilityMeasure μ ∧ NoAtoms μ ∧ MeasurePreserving (⇑T) μ μ ∧ Ergodic (⇑T) μ ∧
      (ModelBridgeC →
        (∀ n : ℕ, ¬ ReaderC.HasSmoothPosVolModel
          (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) X μ T) ∧
        (∀ n : ℕ, ¬ ReaderC.HasSmoothPosVolModel
          (modelWithCornersEuclideanHalfSpace (n + 1)) X μ T)) := by
  obtain ⟨X, mX, μ, hμ, T, hstd, herg, -, hno⟩ := OAI.SmoothObstruction.main
  exact ⟨X, mX, μ, T, hμ, noAtoms_of_oai hstd, herg.toMeasurePreserving, herg, fun MB =>
    ⟨fun n h => hno ((MB X μ T n).1 h), fun n h => hno ((MB X μ T n).2 h)⟩⟩

end SmoothmodelClosure

#print axioms SmoothmodelClosure.main_of_zeroEntropyStrengthening
#print axioms SmoothmodelClosure.frozen_hasModel_example
#print axioms SmoothmodelClosure.closure_A_main_withoutEntropy
#print axioms SmoothmodelClosure.closure_A_reading_main
#print axioms SmoothmodelClosure.closure_A_reading_main_value
#print axioms SmoothmodelClosure.closure_B_readingMain_withoutEntropy
#print axioms SmoothmodelClosure.closure_B_readingMain
#print axioms SmoothmodelClosure.closure_C_reading_thm_1_1
#print axioms SmoothmodelClosure.closure_C_partial
