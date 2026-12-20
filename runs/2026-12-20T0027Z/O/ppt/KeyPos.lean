import OAI.InformationTheory.SecretKey.Main

/-! # Target O, family O113: non-vacuity of OpenAI's `distillableSecretKey` (run 2026-12-20T0027Z).

The O113 closure (`runs/2026-12-19T0627Z/O/ppt/KeyZero.lean`) proves `distillableSecretKey ρ = 0` for the
ten-dimensional state with OpenAI's definitions. That claim is only informative if the definition can be positive:
a definition that is `0` for every state (for instance because no `CompletedKeyScheme` with positive rate exists)
would make the title theorem empty. The release proves no state with positive key.

Plan, in plain words. Take `R = Φ⁺` on `ℂ² ⊗ ℂ²`. Trial `k` gets `k + 1` copies, i.e. the pure state
`ψ_k(i, i') = δ_{i i'} / √d` on `Fin d × Fin d`, `d = copyDim 2 k = 2^(k+1)`. The protocol has no discussion
(outcomes and messages in `Unit`), each party's memory is `d × d` matrices with the Loewner order and its state
functional is `x ↦ x / d` (reference `1/d`, the reduced state of the probe), and the final readout measures the
computational basis, relabelled by a bijection `Fin d ≃ KeyWord (k+1)`. Eve's purification is one-dimensional
(`ψ_k` itself), so the purified entries are the scalars `⟨ψ_k| Π_a ⊗ Π_b |ψ_k⟩ = δ_ab / d`, exactly the ideal key.
So every trial has error `0`, `length k = k + 1`, `lowerRate = 1` and `distillableSecretKey Φ⁺ ≥ 1 > 0`. -/

set_option linter.unusedSectionVars false

namespace TargetO.PPTKeyPos

open OAI.ZeroKey OAI.UnrestrictedQuantum MeasureTheory ComplexOrder

/-! ## Memories and record spaces -/

attribute [local instance] QuantumMemory.additive QuantumMemory.complexModule QuantumMemory.unit QuantumMemory.order

/-- `d × d` complex matrices, as a type of its own (instances below). -/
def Mat (d : ℕ) : Type := Matrix (Fin d) (Fin d) ℂ

instance (d : ℕ) : AddCommGroup (Mat d) := inferInstanceAs (AddCommGroup (Matrix (Fin d) (Fin d) ℂ))
instance (d : ℕ) : Module ℂ (Mat d) := inferInstanceAs (Module ℂ (Matrix (Fin d) (Fin d) ℂ))
instance (d : ℕ) : One (Mat d) := inferInstanceAs (One (Matrix (Fin d) (Fin d) ℂ))
/-- The Loewner order. -/
instance (d : ℕ) : LE (Mat d) := ⟨fun x y => Matrix.PosSemidef (show Matrix (Fin d) (Fin d) ℂ from y - x)⟩

/-- `d × d` complex matrices with the Loewner order. -/
def matMemory (d : ℕ) : QuantumMemory.{0} := ⟨Mat d, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- `ℂ` with the order `0 ≤ c ↔ c` real and nonnegative (`ComplexOrder`). -/
def scalarMemory : QuantumMemory.{0} := ⟨ℂ, inferInstance, inferInstance, inferInstance, ⟨fun x y => x ≤ y⟩⟩

/-- The one-point record space. -/
def unitRecord : ClassicalRecordSpace.{0} := ⟨Unit, inferInstance, inferInstance, ⟨()⟩⟩

/-- A scalar of the scalar memory, as a complex number. -/
def toC (c : scalarMemory.Carrier) : ℂ := c

/-- An element of the memory, as a matrix. -/
def toM {d : ℕ} (x : (matMemory d).Carrier) : Matrix (Fin d) (Fin d) ℂ := x
/-- A matrix, as an element of the memory. -/
def ofM {d : ℕ} (x : Matrix (Fin d) (Fin d) ℂ) : (matMemory d).Carrier := x

theorem toM_sub {d : ℕ} (x y : (matMemory d).Carrier) : toM (x - y) = toM x - toM y := rfl
theorem toM_zero {d : ℕ} : toM (0 : (matMemory d).Carrier) = 0 := rfl
theorem toM_one {d : ℕ} : toM (1 : (matMemory d).Carrier) = 1 := rfl
theorem toM_smul {d : ℕ} (c : ℂ) (x : (matMemory d).Carrier) : toM (c • x) = c • toM x := rfl
theorem toM_ofM {d : ℕ} (x : Matrix (Fin d) (Fin d) ℂ) : toM (ofM x) = x := rfl

theorem matMemory_le {d : ℕ} (x y : (matMemory d).Carrier) : x ≤ y ↔ (toM y - toM x).PosSemidef := Iff.rfl

theorem matMemory_nonneg {d : ℕ} (x : (matMemory d).Carrier) : 0 ≤ x ↔ (toM x).PosSemidef := by
  rw [matMemory_le, toM_zero, sub_zero]

/-! ## The empty discussion: every round's outcome and message is `()` -/

/-- Alice speaks every round, the outcome kernels are the point mass at `()`, the messages are `()`. -/
noncomputable def silent : Discussion Unit Unit where
  alice _ _ := true
  alice_measurable _ := measurable_const
  kernelA _ := ProbabilityTheory.Kernel.const _ (Measure.dirac ())
  kernelB _ := ProbabilityTheory.Kernel.const _ (Measure.dirac ())
  markovA _ := inferInstance
  markovB _ := inferInstance
  sendA _ _ := ()
  sendB _ _ := ()
  sendA_measurable _ := measurable_const
  sendB_measurable _ := measurable_const

/-! ## The local execution: nothing happens during the discussion -/

variable (d : ℕ)

/-- The state functional `x ↦ x / d`: its reference `S 1 = 1/d` is the reduced state of the probe. -/
noncomputable def stateFun : (matMemory d).Carrier →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  ((d : ℂ)⁻¹) • (LinearMap.id : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)

theorem stateFun_apply (x : (matMemory d).Carrier) : stateFun d x = ((d : ℂ)⁻¹) • toM x := rfl

theorem stateFun_positive : PositiveFunctional (stateFun d) := by
  intro x hx
  rw [matMemory_nonneg] at hx
  rw [stateFun_apply]
  refine hx.smul ?_
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  exact Complex.zero_le_real.mpr (by positivity)

theorem stateFun_one_trace [NeZero d] : (stateFun d 1).trace = 1 := by
  rw [stateFun_apply, toM_one, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d))

open Classical in
/-- The instrument with one outcome: the identity operation. -/
noncomputable def idInstrument : ObservableInstrument Unit (matMemory d).Carrier (matMemory d).Carrier where
  operation E := if () ∈ E then LinearMap.id else 0
  positive E _ x hx := by
    by_cases h : () ∈ E
    · simpa [h] using hx
    · simp only [h, ite_false, LinearMap.zero_apply]
      rw [matMemory_nonneg, toM_zero]; exact Matrix.PosSemidef.zero
  total_unit := by simp

theorem one_nonneg' : (0 : (matMemory d).Carrier) ≤ 1 := by
  rw [matMemory_nonneg, toM_one]; exact Matrix.PosSemidef.one

open Classical in
theorem setIntegral_unit {E : Set Unit} (c : ℂ) :
    ∫ _ in E, c ∂(Measure.dirac ()) = if () ∈ E then c else 0 := by
  by_cases h : () ∈ E
  · have : E = Set.univ := Set.eq_univ_of_forall fun u => by cases u; exact h
    subst this; simp
  · have : E = ∅ := Set.eq_empty_of_forall_notMem fun u => by cases u; exact h
    subst this; simp

variable [NeZero d]

open Classical in
/-- The run of the one-outcome instrument: nothing changes. -/
noncomputable def idRun : InstrumentRun (idInstrument d) (stateFun d) where
  law := Measure.dirac ()
  probability := inferInstance
  posterior _ := stateFun d
  posterior_positive _ := stateFun_positive d
  posterior_trace _ := stateFun_one_trace d
  integrable _ _ _ := integrable_const _
  update E _ x i j := by
    rw [setIntegral_unit]
    by_cases h : () ∈ E <;> simp [idInstrument, h]

/-- Alice's (and Bob's) local execution of the silent discussion. -/
noncomputable def silentExecA :
    LocalObservableExecution (ι := Fin d) (fun _ => (matMemory d).Carrier) silent.kernelA silent.sendA where
  state _ _ := stateFun d
  positive_state _ _ := stateFun_positive d
  positive_unit _ := one_nonneg' d
  normalized _ _ := stateFun_one_trace d
  measurable_reference _ := measurable_const
  instrument _ _ := idInstrument d
  run _ _ := idRun d
  run_law _ _ := rfl
  active_update _ _ := Filter.EventuallyEq.rfl
  receive _ _ _ := LinearMap.id
  receive_positive _ _ _ _ hx := hx
  receive_unit _ _ _ := rfl
  passive_update _ _ _ := rfl

/-- Bob's local execution (the same). -/
noncomputable def silentExecB :
    LocalObservableExecution (ι := Fin d) (fun _ => (matMemory d).Carrier) silent.kernelB silent.sendB where
  state _ _ := stateFun d
  positive_state _ _ := stateFun_positive d
  positive_unit _ := one_nonneg' d
  normalized _ _ := stateFun_one_trace d
  measurable_reference _ := measurable_const
  instrument _ _ := idInstrument d
  run _ _ := idRun d
  run_law _ _ := rfl
  active_update _ _ := Filter.EventuallyEq.rfl
  receive _ _ _ := LinearMap.id
  receive_positive _ _ _ _ hx := hx
  receive_unit _ _ _ := rfl
  passive_update _ _ _ := rfl

/-- The incoming state of Alice after the discussion: still `x ↦ x / d`. -/
noncomputable def incomingA :
    IncomingObservableProcess (A := (matMemory d).Carrier) (L := silent.sampler.localField true) silent.probeLaw historyFiltration
      fun n x => AdaptiveQuantum.globalLocalReferenceA silent.sampler silent.kernelA (silentExecA d) n
        (historyPrefix n x) where
  state _ := stateFun d
  positive _ := stateFun_positive d
  positive_unit := one_nonneg' d
  normalized _ := stateFun_one_trace d
  local_measurable := measurable_const
  causality _ _ _ := rfl

/-- The incoming state of Bob. -/
noncomputable def incomingB :
    IncomingObservableProcess (A := (matMemory d).Carrier) (L := silent.sampler.localField false) silent.probeLaw historyFiltration
      fun n x => AdaptiveQuantum.globalLocalReferenceB silent.sampler silent.kernelB (silentExecB d) n
        (historyPrefix n x) where
  state _ := stateFun d
  positive _ := stateFun_positive d
  positive_unit := one_nonneg' d
  normalized _ := stateFun_one_trace d
  local_measurable := measurable_const
  causality _ _ _ := rfl

/-! ## The final readout: measure the computational basis, relabelled by `e : Fin d ≃ K` -/

section Readout

variable {K : Type} [Fintype K] [DecidableEq K] [MeasurableSpace K] [MeasurableSingletonClass K] (e : Fin d ≃ K)

open Classical in
/-- The projector onto the basis vectors whose label lies in `E`. -/
noncomputable def proj (E : Set K) : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i => if e i ∈ E then 1 else 0

theorem proj_posSemidef (E : Set K) : (proj d e E).PosSemidef := by
  classical
  unfold proj
  refine Matrix.PosSemidef.diagonal fun i => ?_
  split_ifs <;> simp

theorem proj_univ : proj d e Set.univ = 1 := by
  classical
  simp [proj, Matrix.diagonal_one]

/-- `c ↦ c • proj E`. -/
noncomputable def projMap (E : Set K) : scalarMemory.Carrier →ₗ[ℂ] (matMemory d).Carrier := by
  exact LinearMap.toSpanSingleton ℂ (Matrix (Fin d) (Fin d) ℂ) (proj d e E)

theorem projMap_apply (E : Set K) (c : scalarMemory.Carrier) :
    toM (projMap d e E c) = toC c • proj d e E := rfl

/-- The basis measurement. -/
noncomputable def basisInstrument : ObservableInstrument K (matMemory d).Carrier scalarMemory.Carrier where
  operation E := projMap d e E
  positive E _ x hx := by
    rw [matMemory_nonneg, projMap_apply]
    exact (proj_posSemidef d e E).smul (show (0 : ℂ) ≤ x from hx)
  total_unit := by
    change ofM ((1 : ℂ) • proj d e Set.univ) = 1
    rw [one_smul, proj_univ]; rfl

theorem basisInstrument_operation (E : Set K) : (basisInstrument d e).operation E = projMap d e E := rfl

/-- The basis projector of one label. -/
noncomputable def projOne (k : K) : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i => if e i = k then 1 else 0

theorem projOne_posSemidef (k : K) : (projOne d e k).PosSemidef := by
  unfold projOne
  refine Matrix.PosSemidef.diagonal fun i => ?_
  split_ifs <;> simp

theorem projOne_trace (k : K) : (projOne d e k).trace = 1 := by
  unfold projOne
  simp only [Matrix.trace_diagonal, ← Equiv.eq_symm_apply, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

variable [Nonempty K]

/-- The law of the basis measurement on the state `x ↦ x / d`: uniform. -/
noncomputable def uniformLaw : Measure K := (PMF.uniformOfFintype K).toMeasure

instance : IsProbabilityMeasure (uniformLaw (K := K)) := by unfold uniformLaw; infer_instance

open Classical in
theorem uniformLaw_restrict_real (E : Set K) (o : K) :
    ((uniformLaw (K := K)).restrict E).real {o} = if o ∈ E then ((Fintype.card K : ℝ))⁻¹ else 0 := by
  rw [Measure.real, Measure.restrict_apply (measurableSet_singleton o)]
  split_ifs with h
  · have hs : ({o} ∩ E : Set K) = {o} := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun hy => hy.1, fun hy => ⟨hy, hy ▸ h⟩⟩
    rw [hs, uniformLaw,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton o), PMF.uniformOfFintype_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · have hs : ({o} ∩ E : Set K) = ∅ := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun hy => h (hy.1 ▸ hy.2)
    rw [hs, measure_empty, ENNReal.toReal_zero]

include e in
theorem card_eq : (Fintype.card K : ℂ) = d := by
  rw [← Fintype.card_congr e, Fintype.card_fin]

/-- The posterior of outcome `k`: `c ↦ c • projOne k`. -/
noncomputable def posteriorMap (k : K) : scalarMemory.Carrier →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ := by
  exact LinearMap.toSpanSingleton ℂ (Matrix (Fin d) (Fin d) ℂ) (projOne d e k)

theorem posteriorMap_apply (k : K) (c : scalarMemory.Carrier) :
    posteriorMap d e k c = toC c • projOne d e k := rfl

/-- The run of the basis measurement. -/
noncomputable def basisRun : InstrumentRun (ι := Fin d) (basisInstrument d e) (stateFun d) where
  law := uniformLaw
  probability := inferInstance
  posterior k := posteriorMap d e k
  posterior_positive k c hc := by
    rw [posteriorMap_apply]
    exact (projOne_posSemidef d e k).smul (show (0 : ℂ) ≤ c from hc)
  posterior_trace k := by
    rw [posteriorMap_apply]
    change ((1 : ℂ) • projOne d e k).trace = 1
    rw [one_smul, projOne_trace]
  integrable _ _ _ := Integrable.of_finite
  update E _ x i j := by
    classical
    rw [integral_fintype _ ]
    swap; · exact Integrable.of_finite
    simp only [uniformLaw_restrict_real, posteriorMap_apply, stateFun_apply, basisInstrument_operation,
      projMap_apply]
    simp only [Matrix.smul_apply, projOne, proj, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      rw [Finset.sum_eq_single (e i)]
      · by_cases h : e i ∈ E
        · simp only [h, ite_true, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, card_eq d e]
        · simp [h]
      · intro o _ ho
        simp [Ne.symm ho]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hij]

/-- Alice's final readout. -/
noncomputable def readoutA : (incomingA d).FiniteReadout (B := scalarMemory.Carrier) (K := K) where
  instrument _ := basisInstrument d e
  run _ := basisRun d e
  positive_unit := show (0 : ℂ) ≤ 1 from zero_le_one
  local_measurable _ := measurable_const

/-- Bob's final readout. -/
noncomputable def readoutB : (incomingB d).FiniteReadout (B := scalarMemory.Carrier) (K := K) where
  instrument _ := basisInstrument d e
  run _ := basisRun d e
  positive_unit := show (0 : ℂ) ≤ 1 from zero_le_one
  local_measurable _ := measurable_const

end Readout

/-! ## The initial reference is the reduced state of the probe -/

theorem keepReference_probe :
    keepReference (outer (localProbe (ι := Fin d)) (localProbe (ι := Fin d))) = ((d : ℂ)⁻¹) • 1 := by
  ext x y
  simp only [keepReference, outer, localProbe, vectorize, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fintype.card_fin]
  by_cases hxy : x = y
  · subst hxy
    rw [Finset.sum_eq_single x]
    · simp only [ite_true, mul_one, star_inv₀, Complex.star_def, Complex.conj_ofReal]
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d), Complex.ofReal_natCast]
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hxy, ite_false, mul_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hix : i = x
    · subst hix; simp [hxy]
    · simp [hix]

theorem initial_reference :
    (silentExecA d).reference 0 (Fin.elim0, Fin.elim0) = keepReference (outer localProbe localProbe) := by
  rw [keepReference_probe]; rfl

theorem initial_referenceB :
    (silentExecB d).reference 0 (Fin.elim0, Fin.elim0) = keepReference (outer localProbe localProbe) := by
  rw [keepReference_probe]; rfl

section Protocol

variable {K : Type} [Fintype K] [DecidableEq K] [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
  (e : Fin d ≃ K)

/-- The measure-and-keep protocol. -/
noncomputable def keyProtocol :
    FiniteProtocol (ι := Fin d) (η := Fin d) (K := K) silent (fun _ => (matMemory d).Carrier)
      (fun _ => (matMemory d).Carrier) (matMemory d).Carrier (matMemory d).Carrier scalarMemory.Carrier
      scalarMemory.Carrier where
  executionA := silentExecA d
  executionB := silentExecB d
  initialA := initial_reference d
  initialB := initial_referenceB d
  incomingA := incomingA d
  incomingB := incomingB d
  readoutA := readoutA d e
  readoutB := readoutB d e

end Protocol

end TargetO.PPTKeyPos
