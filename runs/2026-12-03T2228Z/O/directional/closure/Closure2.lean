import Readings.directional
import ComparatorChallenges.VelocityHemisphere

/-!
# Closure of family `directional` (O151), part 2: `VelocityHemisphere`

Run 2026-12-03T2228Z. `VelocityHemisphere` declares the same names as `DirectionalBallisticity`
(`OAI.DirectionalTransience.annealedLaw`, `Row`, ...), so it cannot be imported next to
`Closure.lean`; the helpers it needs are repeated here in the namespace `DirectionalClosure2`.
Frozen statement: `OAI.DirectionalTransience.positive_probability_transience_velocity_hemisphere`.

## Links (reader theorem, status, frozen theorem or bridge)

* `ReaderA.reading_ballisticity_corollary`: (c) closed modulo `BridgeA_VH`, from the frozen
  corollary (all clauses: nonzero `v`, positive projection, velocity, the two set equalities over
  the Euclidean unit sphere, the closed opposite hemisphere).
* `ReaderB.readingPositiveTransience`: (c) closed modulo `BridgeB_VH`, same frozen theorem.
* `ReaderC.positive_transience`: (c) closed modulo `BridgeC_VH` (`closure_C_corollary`), and
  modulo the weaker `CylC_VH` (`closure_C_corollary_cyl`; `bridgeC_VH_of_cyl` proves
  `BridgeC_VH` from it, with the cylinder uniqueness `ext_of_cyl` repeated from `Closure.lean`).

## Bridges
`BridgeA_VH`, `BridgeB_VH`, `BridgeC_VH` are, word for word, `BridgeA_DT`, `BridgeB_DT`,
`BridgeC_DT` of `Closure.lean`, stated against this module's copy of
`OAI.DirectionalTransience.annealedLaw` (the two frozen files define it identically): each
reader's annealed law, on every measurable path event, equals the frozen annealed law of the
row law transported by `rowDT`. Refutation attempts are recorded in `Closure.lean`; none
succeeded, and the bridges are true mathematically (both sides are probability measures on
`ℕ → ℤ^d` with the same cylinder values `∫ ∏ ω(y_k, y_{k+1} - y_k)`, and cylinders form a
generating π-system).
-/

namespace DirectionalClosure2

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

lemma prob_one_iff_ae {α : Type*} [MeasurableSpace α] {m : Measure α} [IsProbabilityMeasure m]
    {S : Set α} (hS : MeasurableSet S) : m S = 1 ↔ ∀ᵐ x ∂m, x ∈ S := by
  rw [ae_iff]
  exact (prob_compl_eq_zero_iff hS).symm

lemma measurable_coord_fun {d : ℕ} {β : Type*} [MeasurableSpace β] (f : (Fin d → ℤ) → β)
    (n : ℕ) : Measurable (fun X : ℕ → Fin d → ℤ => f (X n)) :=
  (measurable_of_countable f).comp (measurable_pi_apply n)

/-- The escape event `{X_n · ℓ → +∞}`. -/
def escSet {d : ℕ} (ℓ : Fin d → ℝ) : Set (ℕ → Fin d → ℤ) :=
  {X | Tendsto (fun n => ∑ i, (X n i : ℝ) * ℓ i) atTop atTop}

/-- The velocity event `{X_n / n → v}`. -/
def velSet {d : ℕ} (v : Fin d → ℝ) : Set (ℕ → Fin d → ℤ) :=
  {X | Tendsto (fun n : ℕ => fun i => (X n i : ℝ) / (n : ℝ)) atTop (𝓝 v)}

lemma measurableSet_escape {d : ℕ} (ℓ : Fin d → ℝ) : MeasurableSet (escSet ℓ) :=
  measurableSet_tendsto atTop
    (fun n => measurable_coord_fun (fun z : Fin d → ℤ => ∑ i, (z i : ℝ) * ℓ i) n)

lemma measurableSet_velocity {d : ℕ} (v : Fin d → ℝ) : MeasurableSet (velSet v) :=
  measurableSet_tendsto (𝓝 v)
    (fun n => measurable_coord_fun (fun z : Fin d → ℤ => fun i => (z i : ℝ) / (n : ℝ)) n)

/-- The readers' common row subtype. -/
abbrev RRow (d : ℕ) := {p : Fin d × Bool → ℝ // (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1}

/-- Readers' row to the frozen transience row (`NNReal` entries). -/
def rowDT {d : ℕ} (p : RRow d) : OAI.DirectionalTransience.Row d :=
  ⟨fun e => Real.toNNReal (p.1 e), by
    rw [← Real.toNNReal_sum_of_nonneg (fun e _ => p.2.1 e), p.2.2, Real.toNNReal_one]⟩

lemma measurable_rowDT {d : ℕ} : Measurable (rowDT (d := d)) := by
  apply Measurable.subtype_mk
  exact measurable_pi_iff.mpr fun e =>
    measurable_real_toNNReal.comp ((measurable_pi_apply e).comp measurable_subtype_coe)

instance isProb_mapDT {d : ℕ} (μ : Measure (RRow d)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map (rowDT (d := d))) :=
  inferInstance

lemma measurableSet_rrow_ge {d : ℕ} (κ : ℝ) :
    MeasurableSet {p : RRow d | ∀ e, κ ≤ p.1 e} := by
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun e =>
    measurableSet_le measurable_const ((measurable_pi_apply e).comp measurable_subtype_coe)

lemma measurableSet_dt_ge {d : ℕ} (κ : ℝ≥0) :
    MeasurableSet {p : OAI.DirectionalTransience.Row d | ∀ e, κ ≤ p.1 e} := by
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun e =>
    measurableSet_le measurable_const ((measurable_pi_apply e).comp measurable_subtype_coe)

/-- Uniform ellipticity transported. -/
lemma uniform_transport {d : ℕ} (μ : Measure (RRow d)) [IsProbabilityMeasure μ]
    (hμ : ∃ κ : ℝ, 0 < κ ∧ μ {p : RRow d | ∀ e, κ ≤ p.1 e} = 1) :
    OAI.DirectionalTransience.UniformElliptic (μ.map (rowDT (d := d))) := by
  obtain ⟨κ, hκ, h⟩ := hμ
  refine ⟨κ.toNNReal, Real.toNNReal_pos.2 hκ, ?_⟩
  rw [ae_map_iff measurable_rowDT.aemeasurable (measurableSet_dt_ge _)]
  filter_upwards [(prob_one_iff_ae (measurableSet_rrow_ge κ)).1 h] with p hp e
  exact Real.toNNReal_le_toNNReal (hp e)

/-- The sphere of readers B and C is the frozen sphere `dot u u = 1`. -/
lemma sphere_iff {d : ℕ} (u : Fin d → ℝ) :
    ∑ i, u i ^ 2 = 1 ↔ OAI.DirectionalTransience.dot u u = 1 := by
  have : ∑ i, u i ^ 2 = OAI.DirectionalTransience.dot u u :=
    Finset.sum_congr rfl fun i _ => sq (u i)
  rw [this]

lemma euclid_inner {d : ℕ} (v u : EuclideanSpace ℝ (Fin d)) :
    inner ℝ v u = ∑ i, v i * u i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, star_trivial]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma euclid_norm_one {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ = 1 ↔ ∑ i, u i * u i = 1 := by
  rw [← euclid_inner, real_inner_self_eq_norm_sq]
  constructor
  · intro h; rw [h]; norm_num
  · intro h
    have h0 := norm_nonneg u
    nlinarith

/-! ## Bridges (the same Props as `BridgeX_DT` of `Closure.lean`, against this module) -/

/-- Reader A's annealed law is the frozen annealed law of the transported row law. -/
def BridgeA_VH : Prop :=
  ∀ (d : ℕ) (μ : Measure (ReaderA.Row d)) [IsProbabilityMeasure μ] (B : Set (ℕ → Fin d → ℤ)),
    MeasurableSet B →
      ReaderA.annealed μ 0 B = OAI.DirectionalTransience.annealedLaw (μ.map rowDT) B

/-- The path law of any reader-B walk is the frozen annealed law. -/
def BridgeB_VH : Prop :=
  ∀ (d : ℕ) (μ : Measure (ReaderB.Row d)) [IsProbabilityMeasure μ] {Ξ : Type}
    [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P] (env : Ξ → ReaderB.Env d)
    (X : ℕ → Ξ → ReaderB.Zd d), ReaderB.IsWalk d μ 0 P env X →
    ∀ B : Set (ℕ → Fin d → ℤ), MeasurableSet B →
      P ((fun ξ n => X n ξ) ⁻¹' B) = OAI.DirectionalTransience.annealedLaw (μ.map rowDT) B

/-- Reader C's annealed law (any quenched family) is the frozen annealed law. -/
def BridgeC_VH : Prop :=
  ∀ (d : ℕ) (μ : Measure (ReaderC.Row d)) [IsProbabilityMeasure μ]
    (Q : ReaderC.Site d → ReaderC.Env d → Measure (ReaderC.Path d)),
    ReaderC.IsQuenchedFamily Q → ∀ B : Set (ℕ → Fin d → ℤ), MeasurableSet B →
      ReaderC.annealed μ Q 0 B = OAI.DirectionalTransience.annealedLaw (μ.map rowDT) B


/-- Auditor: the frozen annealed law of this module is a probability measure. -/
instance annealedLaw_isProb {d : ℕ} (ν : Measure (OAI.DirectionalTransience.Row d))
    [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (OAI.DirectionalTransience.annealedLaw ν) := by
  have : IsProbabilityMeasure (OAI.DirectionalTransience.initialLaw ν) := by
    unfold OAI.DirectionalTransience.initialLaw OAI.DirectionalTransience.environmentLaw
    infer_instance
  unfold OAI.DirectionalTransience.annealedLaw; infer_instance

instance envLawC_isProb {d : ℕ} (μ : Measure (ReaderC.Row d)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (ReaderC.envLaw μ) := by
  unfold ReaderC.envLaw; infer_instance

/-! ## Uniqueness from point cylinders (proved), and reader C's bridges reduced to cylinders -/

/-- Initial-segment cylinders `{p | ∀ k < n, p k = y k}`. -/
def segCyl {α : Type*} (n : ℕ) (y : ℕ → α) : Set (ℕ → α) := {p | ∀ k < n, p k = y k}

def segCyls (α : Type*) : Set (Set (ℕ → α)) := {S | ∃ n y, S = segCyl n y}

lemma segCyl_inter_of_le {α : Type*} {n m : ℕ} {y z : ℕ → α} (hnm : n ≤ m)
    (hne : (segCyl n y ∩ segCyl m z).Nonempty) : segCyl n y ∩ segCyl m z = segCyl m z := by
  obtain ⟨p, hp1, hp2⟩ := hne
  ext q
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro hq
    refine ⟨fun k hk => ?_, hq⟩
    rw [hq k (lt_of_lt_of_le hk hnm), ← hp2 k (lt_of_lt_of_le hk hnm), hp1 k hk]

lemma isPiSystem_segCyls (α : Type*) : IsPiSystem (segCyls α) := by
  rintro _ ⟨n, y, rfl⟩ _ ⟨m, z, rfl⟩ hne
  rcases le_total n m with h | h
  · exact ⟨m, z, segCyl_inter_of_le h hne⟩
  · rw [Set.inter_comm] at hne ⊢
    exact ⟨n, y, segCyl_inter_of_le h hne⟩

lemma measurableSet_segCyl {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (n : ℕ) (y : ℕ → α) : MeasurableSet (segCyl n y) := by
  have : segCyl n y = ⋂ k, ⋂ (_ : k < n), (fun p : ℕ → α => p k) ⁻¹' {y k} := by
    ext p; simp [segCyl]
  rw [this]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    measurable_pi_apply k (measurableSet_singleton _)

lemma pi_eq_generate_segCyls {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] :
    (MeasurableSpace.pi : MeasurableSpace (ℕ → α)) =
      MeasurableSpace.generateFrom (segCyls α) := by
  apply le_antisymm
  · refine iSup_le fun n => ?_
    have hm : @Measurable _ _ (MeasurableSpace.generateFrom (segCyls α)) _
        (fun p : ℕ → α => p n) := by
      apply @measurable_to_countable' α (ℕ → α) _ _ (MeasurableSpace.generateFrom (segCyls α))
      intro x
      have : (fun p : ℕ → α => p n) ⁻¹' {x} =
          ⋃ y : Fin n → α, segCyl (n + 1) (fun k => if h : k < n then y ⟨k, h⟩ else x) := by
        ext p
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, segCyl,
          Set.mem_setOf_eq]
        constructor
        · intro hp
          refine ⟨fun k => p k.1, fun k hk => ?_⟩
          by_cases h : k < n
          · simp [h]
          · have : k = n := by omega
            subst this; simp [hp]
        · rintro ⟨y, hy⟩
          simpa using hy n (Nat.lt_succ_self n)
      rw [this]
      exact MeasurableSet.iUnion fun y => MeasurableSpace.measurableSet_generateFrom ⟨_, _, rfl⟩
    exact hm.comap_le
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨n, y, rfl⟩
    exact measurableSet_segCyl n y

/-- Two probability measures on `ℕ → α` with the same point-cylinder values are equal. -/
theorem ext_of_cyl {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (m1 m2 : Measure (ℕ → α)) [IsProbabilityMeasure m1] [IsProbabilityMeasure m2]
    (h : ∀ (n : ℕ) (y : Fin (n + 1) → α),
      m1 {p | ∀ k : Fin (n + 1), p k.1 = y k} = m2 {p | ∀ k : Fin (n + 1), p k.1 = y k}) :
    m1 = m2 := by
  refine ext_of_generate_finite (segCyls α) pi_eq_generate_segCyls
    (isPiSystem_segCyls α) ?_ (by simp)
  rintro _ ⟨n, y, rfl⟩
  cases n with
  | zero =>
    have : segCyl 0 y = Set.univ := by ext p; simp [segCyl]
    rw [this]; simp
  | succ n =>
    have : segCyl (n + 1) y =
        {p | ∀ k : Fin (n + 1), p k.1 = (fun k : Fin (n + 1) => y k.1) k} := by
      ext p
      simp only [segCyl, Set.mem_setOf_eq]
      exact ⟨fun hp k => hp k.1 k.2, fun hp k hk => hp ⟨k, hk⟩⟩
    rw [this]
    exact h n _

/-- Reader C's annealed law is a probability measure (the bind of its quenched family). -/
lemma annealedC_measure {d : ℕ} (μ : Measure (ReaderC.Row d)) [IsProbabilityMeasure μ]
    (Q : ReaderC.Site d → ReaderC.Env d → Measure (ReaderC.Path d))
    (hQ : ReaderC.IsQuenchedFamily Q) :
    IsProbabilityMeasure ((ReaderC.envLaw μ).bind (Q 0)) ∧
      ∀ S, MeasurableSet S → (ReaderC.envLaw μ).bind (Q 0) S = ReaderC.annealed μ Q 0 S := by
  have hQm : Measurable (Q 0) := Measure.measurable_of_measurable_coe _ (hQ 0).2
  have hMB : ∀ S, MeasurableSet S → (ReaderC.envLaw μ).bind (Q 0) S = ReaderC.annealed μ Q 0 S :=
    fun S hS => Measure.bind_apply hS hQm.aemeasurable
  refine ⟨⟨?_⟩, hMB⟩
  rw [hMB _ MeasurableSet.univ]
  unfold ReaderC.annealed
  calc ∫⁻ ω, Q 0 ω Set.univ ∂(ReaderC.envLaw μ) = ∫⁻ _, 1 ∂(ReaderC.envLaw μ) :=
        lintegral_congr fun ω => by
          have := ((hQ 0).1 ω).1
          exact measure_univ
    _ = 1 := by rw [lintegral_one, measure_univ]

lemma measurableSet_pcyl {d : ℕ} (n : ℕ) (y : Fin (n + 1) → Fin d → ℤ) :
    MeasurableSet {p : ℕ → Fin d → ℤ | ∀ k : Fin (n + 1), p k.1 = y k} := by
  have : {p : ℕ → Fin d → ℤ | ∀ k : Fin (n + 1), p k.1 = y k} =
      ⋂ k : Fin (n + 1), (fun p : ℕ → Fin d → ℤ => p k.1) ⁻¹' {y k} := by
    ext p; simp
  rw [this]
  exact MeasurableSet.iInter fun k => measurable_pi_apply k.1 (measurableSet_singleton _)

/-- The frozen transience annealed law has reader C's cylinder values. -/
def CylC_VH : Prop :=
  ∀ (d : ℕ) (μ : Measure (ReaderC.Row d)) [IsProbabilityMeasure μ] (n : ℕ)
    (y : Fin (n + 1) → Fin d → ℤ),
    OAI.DirectionalTransience.annealedLaw (μ.map rowDT) {p | ∀ k : Fin (n + 1), p k.1 = y k} =
      ∫⁻ ω, ENNReal.ofReal ((if y 0 = 0 then (1 : ℝ) else 0) *
        ∏ k : Fin n, ReaderC.stepProb ω (y k.castSucc) (y k.succ)) ∂(ReaderC.envLaw μ)

theorem bridgeC_VH_of_cyl (h : CylC_VH) : BridgeC_VH := by
  intro d μ _ Q hQ B hB
  obtain ⟨hP, hMB⟩ := annealedC_measure μ Q hQ
  have hEq : (ReaderC.envLaw μ).bind (Q 0) =
      OAI.DirectionalTransience.annealedLaw (μ.map rowDT) :=
    ext_of_cyl _ _ fun n y => by
      rw [hMB _ (measurableSet_pcyl n y), h d μ n y]
      unfold ReaderC.annealed
      exact lintegral_congr fun ω => ((hQ 0).1 ω).2 n y
  rw [← hMB B hB, hEq]

/-! ## Reader C -/

lemma velC_eq {d : ℕ} (v : Fin d → ℝ) : ReaderC.velocityEvent v = velSet v := by
  ext X
  show Tendsto _ _ _ ↔ Tendsto _ _ _
  have : (fun n : ℕ => fun j => (n : ℝ)⁻¹ * (X n j : ℝ)) =
      fun n : ℕ => fun i => (X n i : ℝ) / (n : ℝ) := by
    funext n i
    rw [div_eq_inv_mul]
  rw [this]

theorem closure_C_corollary (hBr : BridgeC_VH) : type_of% @ReaderC.positive_transience := by
  intro d hd ν _ hν Q hQ ℓ hℓ hpos
  have hE : ∀ u : Fin d → ℝ, ReaderC.annealed ν Q 0 (ReaderC.escape u) =
      OAI.DirectionalTransience.annealedLaw (ν.map rowDT)
        (OAI.DirectionalTransience.TransientPaths u) :=
    fun u => hBr d ν Q hQ (escSet u) (measurableSet_escape u)
  rw [hE ℓ] at hpos
  obtain ⟨v, hv0, hvl, hvel, -, hS1, hS2, hneg⟩ :=
    OAI.DirectionalTransience.positive_probability_transience_velocity_hemisphere hd _
      (uniform_transport ν hν) ℓ hℓ hpos
  refine ⟨v, hv0, hvl, ?_, ?_, ?_, ?_⟩
  · rw [velC_eq, hBr d ν Q hQ _ (measurableSet_velocity v)]
    exact hvel
  · ext u
    show (∑ i, u i ^ 2 = 1 ∧ _) ↔ (∑ i, u i ^ 2 = 1 ∧ _)
    rw [sphere_iff, hE u]
    exact Set.ext_iff.1 hS1 u
  · ext u
    show (∑ i, u i ^ 2 = 1 ∧ _) ↔ (∑ i, u i ^ 2 = 1 ∧ _)
    rw [sphere_iff, hE u]
    exact Set.ext_iff.1 hS2 u
  · intro u hu hvu
    rw [hE u]
    exact hneg u ((sphere_iff u).1 hu) hvu

/-! ## Reader B -/

lemma velB_eq {d : ℕ} {Ξ : Type} (X : ℕ → Ξ → Fin d → ℤ) (v : Fin d → ℝ) :
    ReaderB.VelEv X v = (fun ξ n => X n ξ) ⁻¹' velSet v := by
  ext ξ
  show Tendsto _ _ _ ↔ Tendsto _ _ _
  have : (fun n : ℕ => (n : ℝ)⁻¹ • ReaderB.castvec (X n ξ)) =
      fun n : ℕ => fun i => (X n ξ i : ℝ) / (n : ℝ) := by
    funext n i
    simp [ReaderB.castvec, div_eq_inv_mul]
  rw [this]

theorem closure_B_corollary (hBr : BridgeB_VH) :
    type_of% @ReaderB.readingPositiveTransience := by
  intro d hd ν _ hν ℓ hℓ Ξ _ P _ env X hW hpos
  have hE : ∀ u : Fin d → ℝ, P (ReaderB.A X u) =
      OAI.DirectionalTransience.annealedLaw (ν.map rowDT)
        (OAI.DirectionalTransience.TransientPaths u) :=
    fun u => hBr d ν P env X hW (escSet u) (measurableSet_escape u)
  rw [hE ℓ] at hpos
  obtain ⟨v, hv0, hvl, hvel, -, hS1, hS2, hneg⟩ :=
    OAI.DirectionalTransience.positive_probability_transience_velocity_hemisphere hd _
      (uniform_transport ν hν) ℓ hℓ hpos
  refine ⟨v, hv0, hvl, ?_, ?_, ?_, ?_⟩
  · rw [velB_eq, hBr d ν P env X hW _ (measurableSet_velocity v)]
    exact hvel
  · ext u
    show (∑ i, u i ^ 2 = 1 ∧ _) ↔ (∑ i, u i ^ 2 = 1 ∧ _)
    rw [sphere_iff, hE u]
    exact Set.ext_iff.1 hS1 u
  · ext u
    show (∑ i, u i ^ 2 = 1 ∧ _) ↔ (∑ i, u i ^ 2 = 1 ∧ _)
    rw [sphere_iff, hE u]
    exact Set.ext_iff.1 hS2 u
  · intro u hu hvu
    rw [hE u]
    exact hneg u ((sphere_iff u).1 hu) hvu

/-! ## Reader A -/

lemma annealedA_mono {d : ℕ} (μ : Measure (ReaderA.Row d)) {S T : Set (ℕ → Fin d → ℤ)}
    (h : S ⊆ T) : ReaderA.annealed μ 0 S ≤ ReaderA.annealed μ 0 T :=
  lintegral_mono fun _ => measure_mono h

instance quenchedA_isProb {d : ℕ} (ω : ReaderA.Env d) (x : ReaderA.Site d) :
    IsProbabilityMeasure (ReaderA.quenched ω x) := by
  unfold ReaderA.quenched; infer_instance

instance envLawA_isProb {d : ℕ} (μ : Measure (ReaderA.Row d)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (ReaderA.envLaw μ) := by
  unfold ReaderA.envLaw; infer_instance

lemma annealedA_le_one {d : ℕ} (μ : Measure (ReaderA.Row d)) [IsProbabilityMeasure μ]
    (S : Set (ℕ → Fin d → ℤ)) : ReaderA.annealed μ 0 S ≤ 1 := by
  calc ReaderA.annealed μ 0 S ≤ ∫⁻ _, 1 ∂(ReaderA.envLaw μ) := lintegral_mono fun _ => prob_le_one
    _ = 1 := by rw [lintegral_one, measure_univ]

lemma velA_sub {d : ℕ} (v : Fin d → ℝ) :
    velSet v ⊆ ReaderA.eventLLN (WithLp.toLp 2 v) := by
  intro X hX
  have h := ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).tendsto v).comp hX
  refine h.congr fun n => ?_
  simp only [Function.comp, ReaderA.castE, ← WithLp.toLp_smul]
  congr 1
  funext i
  simp [div_eq_inv_mul]

lemma toLp_ne_zero {d : ℕ} {v : Fin d → ℝ} (hv : v ≠ 0) :
    (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
  intro h
  apply hv
  have := congrArg (WithLp.ofLp (p := 2)) h
  simpa using this

theorem closure_A_corollary (hBr : BridgeA_VH) :
    type_of% @ReaderA.reading_ballisticity_corollary := by
  intro d hd ν _ hν ℓ hℓ hpos
  have hE : ∀ u : EuclideanSpace ℝ (Fin d), ReaderA.annealed ν 0 (ReaderA.eventA u) =
      OAI.DirectionalTransience.annealedLaw (ν.map rowDT)
        (OAI.DirectionalTransience.TransientPaths (WithLp.ofLp u)) :=
    fun u => hBr d ν (escSet (WithLp.ofLp u)) (measurableSet_escape _)
  have hℓ' : (WithLp.ofLp ℓ : Fin d → ℝ) ≠ 0 :=
    fun h => hℓ (by simpa using congrArg (WithLp.toLp 2) h)
  rw [hE ℓ] at hpos
  obtain ⟨v, hv0, hvl, hvel, -, hS1, hS2, hneg⟩ :=
    OAI.DirectionalTransience.positive_probability_transience_velocity_hemisphere hd _
      (uniform_transport ν hν) _ hℓ' hpos
  have hinner : ∀ u : EuclideanSpace ℝ (Fin d),
      inner ℝ (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d)) u =
        OAI.DirectionalTransience.dot v (WithLp.ofLp u) := fun u => by
    rw [euclid_inner]; rfl
  have hnorm : ∀ u : EuclideanSpace ℝ (Fin d),
      ‖u‖ = 1 ↔ OAI.DirectionalTransience.dot (WithLp.ofLp u) (WithLp.ofLp u) = 1 :=
    fun u => euclid_norm_one u
  refine ⟨WithLp.toLp 2 v, toLp_ne_zero hv0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hinner]; exact hvl
  · have h1 : ReaderA.annealed ν 0 (velSet v) = 1 := by
      rw [hBr d ν _ (measurableSet_velocity v)]; exact hvel
    apply le_antisymm (annealedA_le_one ν _)
    rw [← h1]
    exact annealedA_mono ν (velA_sub v)
  · ext u
    show (‖u‖ = 1 ∧ _) ↔ (‖u‖ = 1 ∧ _)
    rw [hnorm, hE u]
    exact Set.ext_iff.1 hS1 (WithLp.ofLp u)
  · ext u
    show (‖u‖ = 1 ∧ _) ↔ (‖u‖ = 1 ∧ _)
    rw [hnorm, hE u, hinner]
    exact Set.ext_iff.1 hS2 (WithLp.ofLp u)
  · intro u hu hvu
    rw [hE u]
    rw [hinner] at hvu
    exact hneg _ ((hnorm u).1 hu) hvu

/-! ## Auditor: the frozen annealed law of this module is a probability measure -/

/-- The frozen transient and velocity path sets are measurable (genuine measure values). -/
lemma measurableSet_transientPaths {d : ℕ} (u : Fin d → ℝ) :
    MeasurableSet (OAI.DirectionalTransience.TransientPaths u) :=
  measurableSet_escape u

lemma measurableSet_velocityPaths {d : ℕ} (v : Fin d → ℝ) :
    MeasurableSet (OAI.DirectionalTransience.VelocityPaths v) :=
  measurableSet_velocity v

/-- Reader C through the cylinder Prop (weaker hypothesis than `BridgeC_VH`). -/
theorem closure_C_corollary_cyl (h : CylC_VH) : type_of% @ReaderC.positive_transience :=
  closure_C_corollary (bridgeC_VH_of_cyl h)

end DirectionalClosure2

#print axioms DirectionalClosure2.closure_A_corollary
#print axioms DirectionalClosure2.closure_B_corollary
#print axioms DirectionalClosure2.closure_C_corollary
#print axioms DirectionalClosure2.closure_C_corollary_cyl
#print axioms DirectionalClosure2.bridgeC_VH_of_cyl
#print axioms DirectionalClosure2.annealedLaw_isProb
#print axioms DirectionalClosure2.measurableSet_transientPaths
#print axioms DirectionalClosure2.measurableSet_velocityPaths
