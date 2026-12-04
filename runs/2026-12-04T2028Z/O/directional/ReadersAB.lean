import Readings.directional

/-!
# O151, readers A and B: their path laws have the readers' cylinder values (run 2026-12-04T2028Z)

Challenge-independent half of the bridges `BridgeA_ZO/DT/VH` and `BridgeB_ZO/DT/VH`
(`runs/2026-12-03T2228Z/O/directional/closure/ClosureZO.lean`, `ClosureDT.lean`, `Closure2.lean`).
Both readers' path laws give the initial-segment cylinder `{X_0 = y_0, …, X_n = y_n}` the mass
`∫ 1{y_0 = 0} ∏_{k<n} ω(y_k, y_{k+1} - y_k) dℙ` (reader C's `stepProb`, `envLaw`), which the frozen laws
also give (`DirectionalCyl.cylZO_gen`, `cylDT_gen`, `DirectionalCyl2.cylDT_gen`); the link modules conclude by
uniqueness on cylinders.

* Reader A (`readerA_law`): the quenched law is Mathlib's Ionescu-Tulcea `trajMeasure` from `δ_x`; its cylinder
  values are computed by induction (`chain_cyl`); they are measurable in `ω`, so `ω ↦ P_{0,ω}` is measurable
  (`Measurable.measure_of_isPiSystem_of_isProbabilityMeasure`, point cylinders generate the path σ-field) and
  reader A's annealed lintegral is the measure `ℙ.bind P_{0,·}` on measurable sets.
* Reader B (`readerB_cyl`): from the characterization `IsWalk` alone. By induction on `n`, the law of the
  environment restricted to `{X_0 = y_0, …, X_n = y_n}` has density `1{y_0 = 0} ∏ ω(y_k, y_{k+1} - y_k)` with
  respect to `ℙ` (`restrict_map_env`): the step uses the conditional-expectation clause on the `𝒢_n`-measurable
  set `{X_{≤n} = y} ∩ {env ∈ E}`, and the steps exhaust the probability (the rows sum to one), so
  `X_{n+1} - X_n` is a unit step almost surely.
-/

namespace DirectionalAB

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal

/-! ## Point cylinders: π-system, generation, uniqueness (copies of the closure's lemmas) -/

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

lemma segCyl_succ {α : Type*} (n : ℕ) (y : ℕ → α) :
    segCyl (n + 1) y = {p | ∀ k : Fin (n + 1), p k.1 = (fun k : Fin (n + 1) => y k.1) k} := by
  ext p
  simp only [segCyl, Set.mem_setOf_eq]
  exact ⟨fun hp k => hp k.1 k.2, fun hp k hk => hp ⟨k, hk⟩⟩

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
    rw [segCyl_succ]
    exact h n _

lemma measurableSet_pcyl {d : ℕ} (n : ℕ) (y : Fin (n + 1) → Fin d → ℤ) :
    MeasurableSet {p : ℕ → Fin d → ℤ | ∀ k : Fin (n + 1), p k.1 = y k} := by
  have : {p : ℕ → Fin d → ℤ | ∀ k : Fin (n + 1), p k.1 = y k} =
      ⋂ k : Fin (n + 1), (fun p : ℕ → Fin d → ℤ => p k.1) ⁻¹' {y k} := by
    ext p; simp
  rw [this]
  exact MeasurableSet.iInter fun k => measurable_pi_apply k.1 (measurableSet_singleton _)

/-! ## Steps and weights -/

lemma stepVecC_eq {d : ℕ} (e : Fin d × Bool) :
    ReaderC.stepVec e = Pi.single e.1 (if e.2 then (1 : ℤ) else -1) := by
  funext j
  simp only [ReaderC.stepVec, Pi.single_apply]

lemma stepVecA_eq {d : ℕ} (e : Fin d × Bool) : ReaderA.stepVec e = ReaderC.stepVec e := by
  rw [stepVecC_eq]; rfl

lemma stepVecB_eq {d : ℕ} (e : Fin d × Bool) : ReaderB.stepVec d e = ReaderC.stepVec e := by
  rw [stepVecC_eq]; rfl

lemma stepVec_inj {d : ℕ} {e e' : Fin d × Bool} (h : ReaderC.stepVec e = ReaderC.stepVec e') :
    e = e' := by
  have hi := congrFun h e.1
  simp only [ReaderC.stepVec, if_true] at hi
  by_cases hj : e.1 = e'.1
  · have h2 : e.2 = e'.2 := by
      rw [if_pos hj] at hi
      cases h1 : e.2 <;> cases h3 : e'.2 <;> simp [h1, h3] at hi ⊢
    exact Prod.ext hj h2
  · rw [if_neg hj] at hi
    split_ifs at hi <;> simp at hi

lemma stepProb_nonneg {d : ℕ} (ω : ReaderC.Env d) (z z' : Fin d → ℤ) :
    0 ≤ ReaderC.stepProb ω z z' := by
  unfold ReaderC.stepProb
  refine Finset.sum_nonneg fun e _ => ?_
  split_ifs
  · exact (ω z).2.1 e
  · exact le_rfl

/-- The one-step weight as an extended real. -/
noncomputable def wE {d : ℕ} (ω : ReaderC.Env d) (z z' : Fin d → ℤ) : ℝ≥0∞ :=
  ∑ e : Fin d × Bool, if z' = z + ReaderC.stepVec e then ENNReal.ofReal ((ω z).1 e) else 0

lemma wE_eq {d : ℕ} (ω : ReaderC.Env d) (z z' : Fin d → ℤ) :
    wE ω z z' = ENNReal.ofReal (ReaderC.stepProb ω z z') := by
  unfold wE ReaderC.stepProb
  rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => by split_ifs; exacts [(ω z).2.1 e, le_rfl])]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

lemma measurable_wE {d : ℕ} (z z' : Fin d → ℤ) : Measurable fun ω : ReaderC.Env d => wE ω z z' := by
  unfold wE
  refine Finset.measurable_sum _ fun e _ => ?_
  split_ifs
  · exact ((measurable_pi_apply e).comp
      (measurable_subtype_coe.comp (measurable_pi_apply z))).ennreal_ofReal
  · exact measurable_const

/-- The cylinder density. -/
noncomputable def dens {d : ℕ} (n : ℕ) (y : Fin (n + 1) → Fin d → ℤ) (ω : ReaderC.Env d) : ℝ≥0∞ :=
  ENNReal.ofReal ((if y 0 = 0 then (1 : ℝ) else 0) *
    ∏ k : Fin n, ReaderC.stepProb ω (y k.castSucc) (y k.succ))

lemma dens_eq {d : ℕ} (n : ℕ) (y : Fin (n + 1) → Fin d → ℤ) (ω : ReaderC.Env d) :
    dens n y ω = (if y 0 = 0 then 1 else 0) * ∏ k : Fin n, wE ω (y k.castSucc) (y k.succ) := by
  unfold dens
  rw [ENNReal.ofReal_mul (by split_ifs <;> norm_num),
    ENNReal.ofReal_prod_of_nonneg (fun k _ => stepProb_nonneg ω _ _)]
  simp_rw [wE_eq]
  congr 1
  split_ifs <;> simp

lemma measurable_dens {d : ℕ} (n : ℕ) (y : Fin (n + 1) → Fin d → ℤ) :
    Measurable (dens n y) := by
  have : dens n y = fun ω => (if y 0 = 0 then 1 else 0) *
      ∏ k : Fin n, wE ω (y k.castSucc) (y k.succ) := funext (dens_eq n y)
  rw [this]
  exact measurable_const.mul (Finset.measurable_prod _ fun k _ => measurable_wE _ _)

lemma dens_succ {d : ℕ} (n : ℕ) (y : Fin (n + 2) → Fin d → ℤ) (ω : ReaderC.Env d) :
    dens (n + 1) y ω = dens n (fun k => y k.castSucc) ω *
      wE ω (y (Fin.last n).castSucc) (y (Fin.last (n + 1))) := by
  rw [dens_eq, dens_eq, Fin.prod_univ_castSucc]
  simp only [Fin.castSucc_zero, Fin.succ_last, mul_assoc]
  rfl

/-! ## A Markov chain on a countable space: cylinder values of `trajMeasure` -/

section Chain

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq α]

theorem chain_cyl (κ : (n : ℕ) → Kernel ((i : Iic n) → α) α) [∀ n, IsMarkovKernel (κ n)]
    (W : α → α → ℝ≥0∞)
    (hκ : ∀ (n : ℕ) (h : (i : Iic n) → α) (x' : α), κ n h {x'} = W (h ⟨n, mem_Iic.2 le_rfl⟩) x')
    (x0 : α) : ∀ (n : ℕ) (y : Fin (n + 1) → α),
    Kernel.trajMeasure (X := fun _ => α) (Measure.dirac x0) κ {p | ∀ k : Fin (n + 1), p k.1 = y k} =
      (if y 0 = x0 then 1 else 0) * ∏ k : Fin n, W (y k.castSucc) (y k.succ) := by
  set T := Kernel.trajMeasure (X := fun _ => α) (Measure.dirac x0) κ with hT
  intro n
  induction n with
  | zero =>
    intro y
    have h0 : T.map (fun z => z 0) = Measure.dirac x0 := by
      have h1 : T.map (fun z => z 0) =
          (T.map (Preorder.frestrictLe 0)).map (fun h => h ⟨0, mem_Iic.2 le_rfl⟩) := by
        rw [Measure.map_map (μ := T) (f := Preorder.frestrictLe (π := fun _ => α) 0)
          (g := fun h : (i : Iic 0) → α => h ⟨0, mem_Iic.2 le_rfl⟩)
          (measurable_pi_apply _) (Preorder.measurable_frestrictLe 0)]
        rfl
      rw [h1, hT, Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
        Measure.map_map (measurable_pi_apply _) (MeasurableEquiv.measurable _)]
      convert Measure.map_id
      funext x
      rfl
    have e1 : {p : ℕ → α | ∀ k : Fin (0 + 1), p k.1 = y k} = (fun z : ℕ → α => z 0) ⁻¹' {y 0} := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h => h 0, fun h k => by rw [Fin.fin_one_eq_zero k]; exact h⟩
    rw [e1, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _), h0,
      Measure.dirac_apply]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    by_cases hy : y 0 = x0
    · simp [hy]
    · simp [hy, Set.indicator, Ne.symm hy]
  | succ n ih =>
    intro y
    set yp : Fin (n + 1) → α := fun k => y k.castSucc with hyp
    set y' := y (Fin.last (n + 1)) with hy'
    let C : Set ((i : Iic n) → α) :=
      {h | ∀ k : Fin (n + 1), h ⟨k.1, mem_Iic.2 (Nat.lt_succ_iff.1 k.2)⟩ = yp k}
    have hC : MeasurableSet C := by
      simp only [C, Set.setOf_forall]
      exact MeasurableSet.iInter fun k => (measurable_pi_apply _) (measurableSet_singleton _)
    have hmap : Measurable fun z : ℕ → α => (Preorder.frestrictLe n z, z (n + 1)) :=
      (Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply _)
    have hpre : {p : ℕ → α | ∀ k : Fin (n + 1 + 1), p k.1 = y k} =
        (fun z : ℕ → α => (Preorder.frestrictLe n z, z (n + 1))) ⁻¹' (C ×ˢ {y'}) := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff]
      constructor
      · intro h
        exact ⟨fun k => h k.castSucc, h (Fin.last _)⟩
      · rintro ⟨h1, h2⟩ k
        refine Fin.lastCases ?_ (fun k => ?_) k
        · exact h2
        · exact h1 k
    have hcylC : T {p : ℕ → α | ∀ k : Fin (n + 1), p k.1 = yp k} =
        T.map (Preorder.frestrictLe n) C := by
      rw [Measure.map_apply (Preorder.measurable_frestrictLe n) hC]
      rfl
    rw [hpre, ← Measure.map_apply hmap (hC.prod (measurableSet_singleton _)), hT,
      ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure, ← hT,
      Measure.compProd_apply_prod hC (measurableSet_singleton _)]
    have hlast : ∀ h ∈ C, κ n h {y'} = W (yp (Fin.last n)) y' := fun h hh => by
      rw [hκ n h y', show h ⟨n, mem_Iic.2 le_rfl⟩ = yp (Fin.last n) from hh (Fin.last n)]
    rw [setLIntegral_congr_fun hC hlast, setLIntegral_const, ← hcylC, ih yp, mul_comm,
      Fin.prod_univ_castSucc]
    simp only [hyp, hy', Fin.castSucc_zero, Fin.succ_castSucc, Fin.succ_last]
    ring

end Chain

/-! ## Reader A -/

section A

lemma transition_singleton {d : ℕ} (ω : ReaderA.Env d) (n : ℕ)
    (h : (i : Iic n) → ReaderA.Site d) (x' : ReaderA.Site d) :
    ReaderA.transition ω n h {x'} = wE ω (h ⟨n, mem_Iic.2 le_rfl⟩) x' := by
  change ((ReaderA.rowPMF (ω (h ⟨n, mem_Iic.2 le_rfl⟩))).map
    (fun e => h ⟨n, mem_Iic.2 le_rfl⟩ + ReaderA.stepVec e)).toMeasure {x'} = _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.map_apply, tsum_fintype, wE]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [stepVecA_eq]
  split_ifs
  · rw [ReaderA.rowPMF, PMF.ofFintype_apply]
  · rfl

lemma quenched_cyl {d : ℕ} (ω : ReaderA.Env d) (x : ReaderA.Site d) (n : ℕ)
    (y : Fin (n + 1) → Fin d → ℤ) :
    ReaderA.quenched ω x {p | ∀ k : Fin (n + 1), p k.1 = y k} =
      (if y 0 = x then 1 else 0) * ∏ k : Fin n, wE ω (y k.castSucc) (y k.succ) :=
  chain_cyl (ReaderA.transition ω) (wE ω) (fun n h x' => transition_singleton ω n h x') x n y

instance quenched_isProb {d : ℕ} (ω : ReaderA.Env d) (x : ReaderA.Site d) :
    IsProbabilityMeasure (ReaderA.quenched ω x) := by
  unfold ReaderA.quenched; infer_instance

lemma measurable_quenched {d : ℕ} (x : ReaderA.Site d) :
    Measurable fun ω : ReaderA.Env d => ReaderA.quenched ω x := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure pi_eq_generate_segCyls
    (isPiSystem_segCyls _) ?_
  rintro _ ⟨n, y, rfl⟩
  cases n with
  | zero =>
    have : segCyl 0 y = Set.univ := by ext p; simp [segCyl]
    simp only [this, measure_univ]
    exact measurable_const
  | succ n =>
    simp only [segCyl_succ, quenched_cyl]
    exact measurable_const.mul (Finset.measurable_prod _ fun k _ => measurable_wE _ _)

instance envLawA_isProb {d : ℕ} (μ : Measure (ReaderA.Row d)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (ReaderA.envLaw μ) := by
  unfold ReaderA.envLaw; infer_instance

/-- Reader A's annealed lintegral is a probability measure with reader C's cylinder values. -/
theorem readerA_law (d : ℕ) (μ : Measure (ReaderA.Row d)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure ((ReaderA.envLaw μ).bind fun ω => ReaderA.quenched ω 0) ∧
    (∀ B : Set (ℕ → Fin d → ℤ), MeasurableSet B →
      ReaderA.annealed μ 0 B = (ReaderA.envLaw μ).bind (fun ω => ReaderA.quenched ω 0) B) ∧
    ∀ (n : ℕ) (y : Fin (n + 1) → Fin d → ℤ),
      (ReaderA.envLaw μ).bind (fun ω => ReaderA.quenched ω 0) {p | ∀ k : Fin (n + 1), p k.1 = y k} =
        ∫⁻ ω, ENNReal.ofReal ((if y 0 = 0 then (1 : ℝ) else 0) *
          ∏ k : Fin n, ReaderC.stepProb ω (y k.castSucc) (y k.succ)) ∂(ReaderC.envLaw μ) := by
  have hm := measurable_quenched (d := d) 0
  have hB : ∀ B : Set (ℕ → Fin d → ℤ), MeasurableSet B →
      ReaderA.annealed μ 0 B = (ReaderA.envLaw μ).bind (fun ω => ReaderA.quenched ω 0) B :=
    fun B hB => (Measure.bind_apply hB hm.aemeasurable).symm
  refine ⟨⟨?_⟩, hB, fun n y => ?_⟩
  · rw [← hB _ MeasurableSet.univ]
    unfold ReaderA.annealed
    simp only [measure_univ, lintegral_one]
  · rw [← hB _ (measurableSet_pcyl n y)]
    unfold ReaderA.annealed
    refine lintegral_congr fun ω => ?_
    rw [quenched_cyl]
    exact (dens_eq n y ω).symm

end A

/-! ## Reader B -/

section B

variable {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]

/-- The cylinder of the walk. -/
def cylX (X : ℕ → Ξ → Fin d → ℤ) (n : ℕ) (y : Fin (n + 1) → Fin d → ℤ) : Set Ξ :=
  {ξ | ∀ k : Fin (n + 1), X k ξ = y k}

lemma measurableSet_cylX {X : ℕ → Ξ → Fin d → ℤ} (hX : ∀ n, Measurable (X n)) (n : ℕ)
    (y : Fin (n + 1) → Fin d → ℤ) : MeasurableSet (cylX X n y) := by
  have : cylX X n y = ⋂ k : Fin (n + 1), X k ⁻¹' {y k} := by ext; simp [cylX]
  rw [this]
  exact MeasurableSet.iInter fun k => hX k (measurableSet_singleton _)

lemma hist_le {μ : Measure (ReaderB.Row d)} {x : Fin d → ℤ} {P : Measure Ξ} {env : Ξ → ReaderB.Env d}
    {X : ℕ → Ξ → Fin d → ℤ} (hW : ReaderB.IsWalk d μ x P env X) (n : ℕ) :
    ReaderB.hist env X n ≤ ‹MeasurableSpace Ξ› := by
  unfold ReaderB.hist
  exact (hW.env_meas.prodMk (measurable_pi_iff.mpr fun i : Fin (n + 1) => hW.X_meas i)).comap_le

lemma measurableSet_hist {env : Ξ → ReaderB.Env d} {X : ℕ → Ξ → Fin d → ℤ} (n : ℕ) (y : Fin (n + 1) → Fin d → ℤ)
    {E : Set (ReaderB.Env d)} (hE : MeasurableSet E) :
    MeasurableSet[ReaderB.hist env X n] (cylX X n y ∩ env ⁻¹' E) := by
  unfold ReaderB.hist
  refine ⟨E ×ˢ {f : Fin (n + 1) → Fin d → ℤ | ∀ k, f k = y k}, hE.prod ?_, ?_⟩
  · simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun k => measurable_pi_apply k (measurableSet_singleton _)
  · ext ξ
    simp [cylX, and_comm]

lemma measurable_envAt {X : ℕ → Ξ → Fin d → ℤ} (hW : ∀ n, Measurable (X n)) {env : Ξ → ReaderB.Env d} (henv : Measurable env)
    (n : ℕ) (e : Fin d × Bool) : Measurable fun ξ => (env ξ (X n ξ)).1 e := by
  have h2 : Measurable fun p : ReaderB.Env d × (Fin d → ℤ) => (p.1 p.2).1 e :=
    measurable_from_prod_countable_left fun z =>
      (measurable_pi_apply e).comp (measurable_subtype_coe.comp (measurable_pi_apply z))
  exact h2.comp (henv.prodMk (hW n))

/-- The step event `X_{n+1} = X_n + e`. -/
def Fe (X : ℕ → Ξ → Fin d → ℤ) (n : ℕ) (e : Fin d × Bool) : Set Ξ :=
  {ξ | X (n + 1) ξ = X n ξ + ReaderB.stepVec d e}

lemma measurableSet_F {X : ℕ → Ξ → Fin d → ℤ} (hX : ∀ n, Measurable (X n)) (n : ℕ)
    (e : Fin d × Bool) : MeasurableSet {ξ | X (n + 1) ξ = X n ξ + ReaderB.stepVec d e} := by
  have : {ξ | X (n + 1) ξ = X n ξ + ReaderB.stepVec d e} =
      (fun ξ => (X (n + 1) ξ, X n ξ + ReaderB.stepVec d e)) ⁻¹'
        {p : (Fin d → ℤ) × (Fin d → ℤ) | p.1 = p.2} := rfl
  rw [this]
  exact ((hX (n + 1)).prodMk ((hX n).add_const _))
    (measurableSet_eq_fun measurable_fst measurable_snd)

lemma F_disj (X : ℕ → Ξ → Fin d → ℤ) (n : ℕ) : Pairwise (Function.onFun Disjoint (Fe X n)) := by
  intro e e' hne
  refine Set.disjoint_left.2 fun ξ h1 h2 => hne ?_
  have h : ReaderB.stepVec d e = ReaderB.stepVec d e' := by
    have := h1.symm.trans h2
    exact add_left_cancel this
  rw [stepVecB_eq, stepVecB_eq] at h
  exact stepVec_inj h

lemma row_sum (p : ReaderB.Row d) : ∑ e, ENNReal.ofReal (p.1 e) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => p.2.1 e), p.2.2, ENNReal.ofReal_one]

/-- The conditional-expectation clause on a `𝒢_n`-measurable set, in `ℝ≥0∞`. -/
lemma step_set {μ : Measure (ReaderB.Row d)} {x : Fin d → ℤ} {P : Measure Ξ} [IsProbabilityMeasure P]
    {env : Ξ → ReaderB.Env d} {X : ℕ → Ξ → Fin d → ℤ} (hW : ReaderB.IsWalk d μ x P env X)
    (n : ℕ) (e : Fin d × Bool) {S : Set Ξ} (hS : MeasurableSet[ReaderB.hist env X n] S) :
    P (S ∩ {ξ | X (n + 1) ξ = X n ξ + ReaderB.stepVec d e}) =
      ∫⁻ ξ in S, ENNReal.ofReal ((env ξ (X n ξ)).1 e) ∂P := by
  have hm := hist_le hW n
  have hS' : MeasurableSet S := hm S hS
  set F := {ξ | X (n + 1) ξ = X n ξ + ReaderB.stepVec d e} with hFdef
  have hF : MeasurableSet F := measurableSet_F hW.X_meas n e
  have hint : Integrable (F.indicator fun _ => (1 : ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hF
  have h1 : ∫ ξ in S, (F.indicator fun _ => (1 : ℝ)) ξ ∂P =
      ∫ ξ in S, (env ξ (X n ξ)).1 e ∂P := by
    rw [← setIntegral_condExp hm hint hS]
    exact setIntegral_congr_ae (hm S hS) ((hW.step n e).mono fun ξ hξ _ => hξ)
  have hfm := measurable_envAt hW.X_meas hW.env_meas n e
  have hnn : ∀ ξ, 0 ≤ (env ξ (X n ξ)).1 e := fun ξ => (env ξ (X n ξ)).2.1 e
  rw [integral_indicator hF, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_restrict_apply hF, Set.inter_comm,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hfm.aestronglyMeasurable] at h1
  have hfin : ∫⁻ ξ in S, ENNReal.ofReal ((env ξ (X n ξ)).1 e) ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in S, 1 ∂P) ?_ (lintegral_mono fun ξ => ?_)
    · simp
    · rw [ENNReal.ofReal_le_one]
      have := Finset.single_le_sum (f := (env ξ (X n ξ)).1) (fun e _ => (env ξ (X n ξ)).2.1 e)
        (Finset.mem_univ e)
      rwa [(env ξ (X n ξ)).2.2] at this
  rw [measureReal_def] at h1
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hfin).1 h1


/-- The unit steps exhaust a `𝒢_n`-measurable set up to a null set. -/
lemma S_null {μ : Measure (ReaderB.Row d)} {x : Fin d → ℤ} {P : Measure Ξ} [IsProbabilityMeasure P]
    {env : Ξ → ReaderB.Env d} {X : ℕ → Ξ → Fin d → ℤ} (hW : ReaderB.IsWalk d μ x P env X)
    (n : ℕ) {S : Set Ξ} (hS : MeasurableSet[ReaderB.hist env X n] S) :
    P (S \ ⋃ e, Fe X n e) = 0 := by
  have hS' : MeasurableSet S := hist_le hW n S hS
  have hU : MeasurableSet (⋃ e, Fe X n e) := MeasurableSet.iUnion fun e => measurableSet_F hW.X_meas n e
  have hSU : P (S ∩ ⋃ e, Fe X n e) = P S := by
    rw [Set.inter_iUnion, measure_iUnion (fun e e' hne => (F_disj X n hne).mono Set.inter_subset_right
      Set.inter_subset_right) (fun e => hS'.inter (measurableSet_F hW.X_meas n e)), tsum_fintype]
    simp_rw [Fe, step_set hW n _ hS]
    rw [← lintegral_finset_sum _ (fun e _ => (measurable_envAt hW.X_meas hW.env_meas n e).ennreal_ofReal)]
    simp_rw [row_sum]
    simp
  have h := measure_inter_add_diff S hU (μ := P)
  rw [hSU] at h
  exact ((ENNReal.add_right_inj (measure_ne_top P S)).1 (h.trans (add_zero _).symm))

/-- On `{X_{≤n} = y_{≤n}} ∩ {env ∈ E}`, the event `X_{n+1} = y_{n+1}` splits along the unit steps. -/
lemma cyl_split {μ : Measure (ReaderB.Row d)} {x : Fin d → ℤ} {P : Measure Ξ} [IsProbabilityMeasure P]
    {env : Ξ → ReaderB.Env d} {X : ℕ → Ξ → Fin d → ℤ} (hW : ReaderB.IsWalk d μ x P env X)
    (n : ℕ) (y : Fin (n + 2) → Fin d → ℤ) {E : Set (ReaderB.Env d)} (hE : MeasurableSet E) :
    P (cylX X (n + 1) y ∩ env ⁻¹' E) =
      ∑ e, if y (Fin.last (n + 1)) = y (Fin.last n).castSucc + ReaderB.stepVec d e then
        P ((cylX X n (fun k => y k.castSucc) ∩ env ⁻¹' E) ∩ Fe X n e) else 0 := by
  set S := cylX X n (fun k => y k.castSucc) ∩ env ⁻¹' E with hSdef
  have hSh : MeasurableSet[ReaderB.hist env X n] S := measurableSet_hist n _ hE
  have hS' : MeasurableSet S := hist_le hW n S hSh
  set a := y (Fin.last n).castSucc
  set y' := y (Fin.last (n + 1))
  have hXa : ∀ ξ ∈ S, X n ξ = a := fun ξ hξ => hξ.1 (Fin.last n)
  have hG : cylX X (n + 1) y ∩ env ⁻¹' E = S ∩ {ξ | X (n + 1) ξ = y'} := by
    ext ξ
    simp only [cylX, hSdef, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun k => h1 k.castSucc, h2⟩, h1 (Fin.last _)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨fun k => ?_, h2⟩
      refine Fin.lastCases ?_ (fun k => ?_) k
      · exact h3
      · exact h1 k
  have hGm : MeasurableSet {ξ | X (n + 1) ξ = y'} := hW.X_meas (n + 1) (measurableSet_singleton _)
  have hU : MeasurableSet (⋃ e, Fe X n e) := MeasurableSet.iUnion fun e => measurableSet_F hW.X_meas n e
  -- drop the null set `S \ ⋃ F_e`
  have h1 : P (S ∩ {ξ | X (n + 1) ξ = y'}) = P ((S ∩ {ξ | X (n + 1) ξ = y'}) ∩ ⋃ e, Fe X n e) := by
    have h := measure_inter_add_diff (S ∩ {ξ | X (n + 1) ξ = y'}) hU (μ := P)
    have h0 : P ((S ∩ {ξ | X (n + 1) ξ = y'}) \ ⋃ e, Fe X n e) = 0 :=
      measure_mono_null (Set.diff_subset_diff_left Set.inter_subset_left) (S_null hW n hSh)
    rw [h0, add_zero] at h
    exact h.symm
  have h2 : (S ∩ {ξ | X (n + 1) ξ = y'}) ∩ ⋃ e, Fe X n e =
      ⋃ e, (S ∩ Fe X n e) ∩ {_ξ | y' = a + ReaderB.stepVec d e} := by
    ext ξ
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_setOf_eq, Fe]
    constructor
    · rintro ⟨⟨hS, hy⟩, e, he⟩
      exact ⟨e, ⟨hS, he⟩, by rw [← hy, he, hXa ξ hS]⟩
    · rintro ⟨e, ⟨hS, he⟩, hy⟩
      exact ⟨⟨hS, by rw [he, hXa ξ hS, hy]⟩, e, he⟩
  rw [hG, h1, h2, measure_iUnion, tsum_fintype]
  · refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs with hy
    · congr 1
      ext ξ; simp [hy]
    · have : {_ξ : Ξ | y' = a + ReaderB.stepVec d e} = ∅ := by
        ext; simp [hy]
      rw [this, Set.inter_empty, measure_empty]
  · intro e e' hne
    exact (F_disj X n hne).mono (fun ξ h => h.1.2) (fun ξ h => h.1.2)
  · intro e
    refine (hS'.inter (measurableSet_F hW.X_meas n e)).inter ?_
    by_cases hy : y' = a + ReaderB.stepVec d e
    · simp [hy]
    · simp [hy]

/-- Reader B's walk: the environment law restricted to a cylinder has the cylinder density. -/
theorem restrict_map_env {μ : Measure (ReaderB.Row d)} [IsProbabilityMeasure μ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {env : Ξ → ReaderB.Env d} {X : ℕ → Ξ → Fin d → ℤ}
    (hW : ReaderB.IsWalk d μ 0 P env X) :
    ∀ (n : ℕ) (y : Fin (n + 1) → Fin d → ℤ),
      (P.restrict (cylX X n y)).map env = (ReaderC.envLaw μ).withDensity (dens n y) := by
  have hEnv : P.map env = ReaderC.envLaw μ := hW.env_law
  intro n
  induction n with
  | zero =>
    intro y
    ext E hE
    rw [Measure.map_apply hW.env_meas hE, Measure.restrict_apply (hW.env_meas hE),
      withDensity_apply _ hE]
    have hd : dens 0 y = fun _ => if y 0 = 0 then 1 else 0 := by
      funext ω; rw [dens_eq]; simp
    rw [hd]
    have hc : cylX X 0 y = {ξ | X 0 ξ = y 0} := by
      ext ξ; simp only [cylX, Set.mem_setOf_eq]
      exact ⟨fun h => h 0, fun h k => by rw [Fin.fin_one_eq_zero k]; exact h⟩
    rw [hc]
    by_cases hy : y 0 = 0
    · simp only [hy, if_true, setLIntegral_const, one_mul]
      have hnull : P {ξ | X 0 ξ = 0}ᶜ = 0 := by
        have := hW.start
        rw [ae_iff] at this
        exact this
      rw [measure_inter_conull hnull, ← Measure.map_apply hW.env_meas hE, hEnv]
    · simp only [hy, if_false, lintegral_zero]
      refine measure_mono_null Set.inter_subset_right ?_
      have := hW.start
      rw [ae_iff] at this
      refine measure_mono_null (fun ξ hξ => ?_) this
      simp only [Set.mem_setOf_eq] at hξ ⊢
      rw [hξ]; exact hy
  | succ n ih =>
    intro y
    ext E hE
    rw [Measure.map_apply hW.env_meas hE, Measure.restrict_apply (hW.env_meas hE),
      withDensity_apply _ hE, Set.inter_comm, cyl_split hW n y hE]
    set yp : Fin (n + 1) → Fin d → ℤ := fun k => y k.castSucc
    set a := y (Fin.last n).castSucc
    have hterm : ∀ e, P ((cylX X n yp ∩ env ⁻¹' E) ∩ Fe X n e) =
        ∫⁻ ω in E, dens n yp ω * ENNReal.ofReal ((ω a).1 e) ∂(ReaderC.envLaw μ) := by
      intro e
      have hSh := measurableSet_hist (X := X) (env := env) n yp hE
      have hS' := hist_le hW n _ hSh
      rw [Fe, step_set hW n e hSh]
      have hfm : Measurable fun ω : ReaderB.Env d => ENNReal.ofReal ((ω a).1 e) :=
        ((measurable_pi_apply e).comp (measurable_subtype_coe.comp (measurable_pi_apply a))).ennreal_ofReal
      calc ∫⁻ ξ in cylX X n yp ∩ env ⁻¹' E, ENNReal.ofReal ((env ξ (X n ξ)).1 e) ∂P
          = ∫⁻ ξ in cylX X n yp ∩ env ⁻¹' E, ENNReal.ofReal ((env ξ a).1 e) ∂P := by
            refine setLIntegral_congr_fun hS' fun ξ hξ => ?_
            rw [show X n ξ = a from hξ.1 (Fin.last n)]
        _ = ∫⁻ ξ in env ⁻¹' E, ENNReal.ofReal ((env ξ a).1 e) ∂(P.restrict (cylX X n yp)) := by
            rw [Measure.restrict_restrict (hW.env_meas hE), Set.inter_comm]
        _ = ∫⁻ ω in E, ENNReal.ofReal ((ω a).1 e) ∂((P.restrict (cylX X n yp)).map env) := by
            rw [setLIntegral_map hE hfm hW.env_meas]
        _ = _ := by
            rw [ih yp, setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_dens n yp) hfm hE]
            rfl
    simp_rw [hterm]
    have hfm : ∀ e, Measurable fun ω : ReaderB.Env d => ENNReal.ofReal ((ω a).1 e) := fun e =>
      ((measurable_pi_apply e).comp (measurable_subtype_coe.comp (measurable_pi_apply a))).ennreal_ofReal
    have hR : ∀ ω, dens (n + 1) y ω = ∑ e, if y (Fin.last (n + 1)) = a + ReaderB.stepVec d e then
        dens n yp ω * ENNReal.ofReal ((ω a).1 e) else 0 := by
      intro ω
      rw [dens_succ, wE, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [stepVecB_eq]
      split_ifs <;> first | rfl | simp
    rw [lintegral_congr (fun ω => hR ω), lintegral_finset_sum _ (fun e _ => by
      split_ifs
      · exact (measurable_dens n yp).mul (hfm e)
      · exact measurable_const)]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp

/-- Reader B's path law is a probability measure with reader C's cylinder values. -/
theorem readerB_law {μ : Measure (ReaderB.Row d)} [IsProbabilityMeasure μ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {env : Ξ → ReaderB.Env d} {X : ℕ → Ξ → Fin d → ℤ}
    (hW : ReaderB.IsWalk d μ 0 P env X) :
    IsProbabilityMeasure (P.map fun ξ n => X n ξ) ∧
    (∀ B : Set (ℕ → Fin d → ℤ), MeasurableSet B →
      P ((fun ξ n => X n ξ) ⁻¹' B) = P.map (fun ξ n => X n ξ) B) ∧
    ∀ (n : ℕ) (y : Fin (n + 1) → Fin d → ℤ),
      P.map (fun ξ n => X n ξ) {p | ∀ k : Fin (n + 1), p k.1 = y k} =
        ∫⁻ ω, ENNReal.ofReal ((if y 0 = 0 then (1 : ℝ) else 0) *
          ∏ k : Fin n, ReaderC.stepProb ω (y k.castSucc) (y k.succ)) ∂(ReaderC.envLaw μ) := by
  have hm : Measurable fun ξ n => X n ξ := measurable_pi_iff.mpr hW.X_meas
  refine ⟨inferInstance, fun B hB => (Measure.map_apply hm hB).symm,
    fun n y => ?_⟩
  rw [Measure.map_apply hm (measurableSet_pcyl n y)]
  have h : ((P.restrict (cylX X n y)).map env) Set.univ =
      ((ReaderC.envLaw μ).withDensity (dens n y)) Set.univ := by rw [restrict_map_env hW n y]
  rw [Measure.map_apply hW.env_meas MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h
  exact h

end B

end DirectionalAB

#print axioms DirectionalAB.readerA_law
#print axioms DirectionalAB.readerB_law
