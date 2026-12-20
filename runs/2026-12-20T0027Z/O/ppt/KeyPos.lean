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

/-! ## The state: `Φ⁺` and its copies -/

/-- The maximally entangled vector on `Fin d × Fin d`, `δ_{i j} / √d`. -/
noncomputable def psi (n : ℕ) : Fin n × Fin n → ℂ := fun p => if p.1 = p.2 then ((Real.sqrt n : ℝ) : ℂ)⁻¹ else 0

/-- `Φ⁺ = |ψ⟩⟨ψ|` on `ℂ² ⊗ ℂ²`. -/
noncomputable def phiPlus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := outer (psi 2) (psi 2)

theorem copyDim_succ (k : ℕ) : copyDim 2 (k + 1) = copyDim 2 k * 2 := rfl

theorem copyDim_eq (k : ℕ) : copyDim 2 k = 2 ^ (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [copyDim_succ, ih]; ring

instance (k : ℕ) : NeZero (copyDim 2 k) := ⟨by rw [copyDim_eq]; positivity⟩

theorem positiveCopies_zero {a b : ℕ} (R : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ) :
    positiveCopies R 0 = R := rfl

theorem positiveCopies_succ {a b : ℕ} (R : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ) (k : ℕ) :
    positiveCopies R (k + 1) = groupTensor (positiveCopies R k) R := rfl

theorem psi_mul (n : ℕ) (p : Fin (n * 2) × Fin (n * 2)) :
    psi (n * 2) p = psi n ((groupIndex n n 2 2 p).1) * psi 2 ((groupIndex n n 2 2 p).2) := by
  simp only [psi, groupIndex, Equiv.coe_fn_mk]
  have hs : ((Real.sqrt ((n * 2 : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ = ((Real.sqrt n : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg n), Nat.cast_mul, Nat.cast_ofNat]
  have key : p.1 = p.2 ↔ (finProdFinEquiv.symm p.1).1 = (finProdFinEquiv.symm p.2).1 ∧
      (finProdFinEquiv.symm p.1).2 = (finProdFinEquiv.symm p.2).2 := by
    rw [← Prod.ext_iff, finProdFinEquiv.symm.injective.eq_iff]
  by_cases h : p.1 = p.2
  · have h' := key.mp h
    simp only [h, ite_true, h'.1, h'.2, hs, Nat.cast_ofNat]
  · have h' := mt key.mpr h
    rw [not_and_or] at h'
    simp only [h, ite_false]
    rcases h' with h' | h' <;> simp only [h', ite_false, zero_mul, mul_zero]

theorem groupTensor_outer {n : ℕ} (u : Fin n × Fin n → ℂ) (v : Fin 2 × Fin 2 → ℂ) :
    groupTensor (outer u u) (outer v v) =
      outer (fun p => u ((groupIndex n n 2 2 p).1) * v ((groupIndex n n 2 2 p).2))
        (fun p => u ((groupIndex n n 2 2 p).1) * v ((groupIndex n n 2 2 p).2)) := by
  ext p q
  simp only [groupTensor, outer, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, star_mul']
  ring

theorem positiveCopies_phiPlus (k : ℕ) : positiveCopies phiPlus k = outer (psi (copyDim 2 k)) (psi (copyDim 2 k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [positiveCopies_succ, ih, phiPlus, groupTensor_outer]
    congr 1 <;> funext p <;> exact (psi_mul (copyDim 2 k) p).symm

/-! ## Measures on a one-point space -/

section OnePoint

variable {T : Type} [MeasurableSpace T] [Subsingleton T]

theorem set_cases (S : Set T) : S = ∅ ∨ S = Set.univ := by
  by_cases h : S.Nonempty
  · obtain ⟨t, ht⟩ := h
    exact Or.inr (Set.eq_univ_of_forall fun u => Subsingleton.elim t u ▸ ht)
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp h)

theorem prob_eq_dirac (ν : Measure T) [IsProbabilityMeasure ν] (t : T) : ν = Measure.dirac t := by
  ext S hS
  rcases set_cases S with h | h
  · subst h; simp
  · subst h; simp

theorem signed_rnDeriv_eq (ν : Measure T) [IsProbabilityMeasure ν] (s : SignedMeasure T) (t : T) :
    s.rnDeriv ν t = s Set.univ := by
  have hac : s ≪ᵥ ν.toENNRealVectorMeasure := by
    intro S hS
    by_cases hm : MeasurableSet S
    · rw [Measure.toENNRealVectorMeasure_apply_measurable hm] at hS
      rcases set_cases S with h | h
      · subst h; exact s.empty
      · subst h; simp at hS
    · exact s.not_measurable hm
  have h := congrArg (fun v : SignedMeasure T => v Set.univ) (s.withDensityᵥ_rnDeriv_eq ν hac)
  have key : ∀ f : T → ℝ, StronglyMeasurable f → ∫ x, f x ∂ν = f t := fun f hf => by
    rw [prob_eq_dirac ν t]; exact integral_dirac' f t hf
  have hi : ∫ x, s.rnDeriv ν x ∂ν = s.rnDeriv ν t := key _ (s.measurable_rnDeriv _).stronglyMeasurable
  rw [withDensityᵥ_apply (s.integrable_rnDeriv ν) MeasurableSet.univ, Measure.restrict_univ, hi] at h
  exact h

theorem complex_rnDeriv_eq (ν : Measure T) [IsProbabilityMeasure ν] (c : ComplexMeasure T) (t : T) :
    c.rnDeriv ν t = c Set.univ := by
  apply Complex.ext
  · change (ComplexMeasure.re c).rnDeriv ν t = (c Set.univ).re
    rw [signed_rnDeriv_eq]; rfl
  · change (ComplexMeasure.im c).rnDeriv ν t = (c Set.univ).im
    rw [signed_rnDeriv_eq]; rfl

end OnePoint

theorem cm_sum_apply {T : Type} [MeasurableSpace T] {ι : Type} (s : Finset ι) (f : ι → ComplexMeasure T)
    (S : Set T) : (∑ i ∈ s, f i) S = ∑ i ∈ s, f i S := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, ← ih]; rfl

instance : IsProbabilityMeasure silent.probeLaw := by
  unfold Discussion.probeLaw
  infer_instance

instance : IsProbabilityMeasure silent.transcriptLaw := by
  unfold Discussion.transcriptLaw
  infer_instance

/-- The mass of one purified entry: a constant density integrates to itself. -/
theorem entry_univ (c : ℂ) :
    ((silent.probeLaw.withDensityᵥ fun _ => c).map silent.sampler.publicRecord) Set.univ = c := by
  rw [VectorMeasure.map_apply _ (measurable_of_subsingleton_codomain _) MeasurableSet.univ, Set.preimage_univ,
    withDensityᵥ_apply (integrable_const c) MeasurableSet.univ, Measure.restrict_univ, integral_const,
    probReal_univ, one_smul]

/-! ## The purified entries of the protocol: the ideal key -/

/-- Eve's (trivial) purification of `|ψ⟩⟨ψ|`: the column `ψ`. -/
noncomputable def pur (n : ℕ) : Matrix (Fin n × Fin n) (Fin 1) ℂ := fun p _ => psi n p

theorem pur_mul (n : ℕ) : pur n * (pur n).conjTranspose = outer (psi n) (psi n) := by
  ext p q
  simp [pur, outer, Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem pf_pur (n : ℕ) (x : Fin 1) (i : Fin n × Fin n) : purificationFilter (pur n) x i = (n : ℂ) * psi n i := by
  simp only [purificationFilter, Matrix.smul_apply, Matrix.transpose_apply, pur, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, smul_eq_mul]
  rw [Real.sqrt_mul_self (Nat.cast_nonneg n), Complex.ofReal_natCast]

theorem psi_normSq (n : ℕ) [NeZero n] (u : Fin n) : psi n (u, u) * star (psi n (u, u)) = (n : ℂ)⁻¹ := by
  simp only [psi, ite_true, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]

section Entries

variable {K : Type} [Fintype K] [DecidableEq K] (e : Fin d ≃ K)

theorem proj_single_apply (a : K) (u v : Fin d) :
    proj d e {a} u v = if u = v then (if e u = a then 1 else 0) else 0 := by
  classical
  simp only [proj, Matrix.diagonal_apply, Set.mem_singleton_iff]

theorem key_sum (a b : K) :
    ∑ i : Fin d × Fin d, ∑ j : Fin d × Fin d,
      (purificationFilter (pur d) 0 i * star (purificationFilter (pur d) 0 j)) *
        ((((d : ℂ)⁻¹) • proj d e {a}) i.1 j.1 * (((d : ℂ)⁻¹) • proj d e {b}) i.2 j.2) =
      if a = b then (d : ℂ)⁻¹ else 0 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  -- only `j = i` contributes
  have inner : ∀ i : Fin d × Fin d, ∑ j : Fin d × Fin d,
      (purificationFilter (pur d) 0 i * star (purificationFilter (pur d) 0 j)) *
        ((((d : ℂ)⁻¹) • proj d e {a}) i.1 j.1 * (((d : ℂ)⁻¹) • proj d e {b}) i.2 j.2) =
      psi d i * star (psi d i) * ((if e i.1 = a then 1 else 0) * (if e i.2 = b then 1 else 0)) := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp only [pf_pur, Matrix.smul_apply, proj_single_apply, ite_true, smul_eq_mul, star_mul', star_natCast]
      field_simp
    · intro j _ hj
      simp only [Matrix.smul_apply, proj_single_apply, smul_eq_mul]
      by_cases h1 : i.1 = j.1
      · have h2 : i.2 ≠ j.2 := fun h2 => hj (Prod.ext h1 h2).symm
        simp [h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [inner]
  rw [Fintype.sum_prod_type]
  have diag : ∀ u : Fin d, ∑ v : Fin d, psi d (u, v) * star (psi d (u, v)) *
      ((if e (u, v).1 = a then 1 else 0) * (if e (u, v).2 = b then 1 else 0)) =
      (d : ℂ)⁻¹ * ((if e u = a then 1 else 0) * (if e u = b then 1 else 0)) := by
    intro u
    rw [Finset.sum_eq_single u]
    · rw [psi_normSq]
    · intro v _ hv
      simp [psi, Ne.symm hv]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [diag]
  rw [Finset.sum_eq_single (e.symm a)]
  · by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  · intro u _ hu
    have : e u ≠ a := fun h => hu (by rw [← h, Equiv.symm_apply_apply])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

end Entries

theorem entry_univ' (f : (ℕ → Unit) → ℂ) :
    ((silent.probeLaw.withDensityᵥ f).map silent.sampler.publicRecord) Set.univ = f default := by
  have : f = fun _ => f default := funext fun ω => congrArg f (Subsingleton.elim ω default)
  rw [this, entry_univ]

theorem readout_value {K : Type} [Fintype K] [DecidableEq K] [MeasurableSpace K] [MeasurableSingletonClass K]
    [Nonempty K] (e : Fin d ≃ K) (a : K) (ω : ℕ → Unit) :
    (keyProtocol d e).readoutA.value a ω = ((d : ℂ)⁻¹) • proj d e {a} ∧
      (keyProtocol d e).readoutB.value a ω = ((d : ℂ)⁻¹) • proj d e {a} := by
  constructor <;>
  · change stateFun d (projMap d e {a} 1) = _
    rw [stateFun_apply, projMap_apply]
    change ((d : ℂ)⁻¹) • ((1 : ℂ) • proj d e {a}) = _
    rw [one_smul]

/-! ## The trials and the scheme -/

section Trial

variable (k : ℕ)

/-- Label the `2^(k+1)` basis vectors by key words of length `k + 1`. -/
noncomputable def keyEquiv : Fin (copyDim 2 k) ≃ KeyWord (k + 1) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_keyWord, copyDim_eq])

instance : Nonempty (KeyWord (k + 1)) := ⟨keyEquiv k ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩

/-- The key implementation of trial `k`. -/
noncomputable def impl : KeyImplementation.{0} (copyDim 2 k) (copyDim 2 k) (k + 1) unitRecord where
  outcomes := unitRecord
  discussion := silent
  memoryA _ := matMemory (copyDim 2 k)
  memoryB _ := matMemory (copyDim 2 k)
  incomingMemoryA := matMemory (copyDim 2 k)
  incomingMemoryB := matMemory (copyDim 2 k)
  outgoingMemoryA := scalarMemory
  outgoingMemoryB := scalarMemory
  protocol := keyProtocol (copyDim 2 k) (keyEquiv k)

/-- The ideal key blocks with a trivial Eve: `δ_ab / 2^(k+1)`. -/
noncomputable def idealBlock (a b : KeyWord (k + 1)) : Matrix (Fin 1) (Fin 1) ℂ :=
  idealFiniteBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) a b

theorem idealBlock_posSemidef (a b : KeyWord (k + 1)) : (idealBlock k a b).PosSemidef := by
  unfold idealBlock idealFiniteBlocks
  split_ifs
  · refine Matrix.PosSemidef.one.smul ?_
    have h := Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (Fintype.card (KeyWord (k + 1)))))
    simpa using h
  · exact Matrix.PosSemidef.zero

theorem entries_univ (a b : KeyWord (k + 1)) (x y : Fin 1) :
    (publicPurifiedEntries (impl k).discussion.probeLaw (impl k).discussion.sampler.publicRecord
      (impl k).protocol.completeReference (pur (copyDim 2 k)) a b x y) Set.univ = idealBlock k a b x y := by
  have hx : x = 0 := Subsingleton.elim x 0
  have hy : y = 0 := Subsingleton.elim y 0
  subst hx; subst hy
  unfold publicPurifiedEntries
  rw [cm_sum_apply]
  simp_rw [cm_sum_apply]
  change ∑ i : Fin (copyDim 2 k) × Fin (copyDim 2 k), ∑ j : Fin (copyDim 2 k) × Fin (copyDim 2 k),
      (purificationFilter (pur (copyDim 2 k)) 0 i * star (purificationFilter (pur (copyDim 2 k)) 0 j)) •
        ((silent.probeLaw.withDensityᵥ fun ω =>
          (keyProtocol (copyDim 2 k) (keyEquiv k)).completeReference a b ω i j).map
          silent.sampler.publicRecord) Set.univ = _
  simp only [entry_univ', smul_eq_mul, FiniteProtocol.completeReference, Matrix.kroneckerMap_apply,
    (readout_value _ (keyEquiv k) a default).1, (readout_value _ (keyEquiv k) b default).2]
  rw [key_sum]
  simp only [idealBlock, idealFiniteBlocks, Matrix.one_apply, card_keyWord, Fin.isValue]
  by_cases hab : a = b
  · simp only [hab, ite_true, copyDim_eq, Nat.cast_pow, Nat.cast_ofNat, one_div]
    simp
  · simp [hab]

instance : Subsingleton unitRecord.Carrier := inferInstanceAs (Subsingleton Unit)

instance : IsProbabilityMeasure (impl k).discussion.transcriptLaw := by
  unfold Discussion.transcriptLaw Discussion.probeLaw
  infer_instance

theorem output_eq (a b : KeyWord (k + 1)) (t : ℕ → unitRecord.Carrier) :
    positiveEntryDensity (fun x y => publicPurifiedEntries (impl k).discussion.probeLaw
      (impl k).discussion.sampler.publicRecord (impl k).protocol.completeReference (pur (copyDim 2 k)) a b x y)
      (impl k).discussion.transcriptLaw t = idealBlock k a b := by
  have hD : (fun x y : Fin 1 => (publicPurifiedEntries (impl k).discussion.probeLaw
      (impl k).discussion.sampler.publicRecord (impl k).protocol.completeReference (pur (copyDim 2 k)) a b x y).rnDeriv
        (impl k).discussion.transcriptLaw t) = idealBlock k a b := by
    funext x y
    rw [complex_rnDeriv_eq, entries_univ]
  unfold positiveEntryDensity
  simp only [hD, idealBlock_posSemidef, ite_true]

/-- The key state of trial `k`: the ideal key, Eve trivial. -/
noncomputable def keyDensity : KeyDensity (impl k).discussion.transcriptLaw (KeyWord (k + 1)) (Fin 1) where
  block a b _ := idealBlock k a b
  measurable _ _ := measurable_const
  positive a b _ := idealBlock_posSemidef k a b
  integrable _ _ := integrable_const _
  normalized := by
    have htr : ∀ a b : KeyWord (k + 1), (idealBlock k a b).trace.re =
        if a = b then ((Fintype.card (KeyWord (k + 1)) : ℝ))⁻¹ else 0 := by
      intro a b
      unfold idealBlock idealFiniteBlocks
      split_ifs <;> simp
    have hc : (Fintype.card (KeyWord (k + 1)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [integral_const, probReal_univ, one_smul, htr, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hc

/-- Eve's state: trivial. -/
noncomputable def eveDensity : EveDensity (impl k).discussion.transcriptLaw (Fin 1) where
  block _ := 1
  measurable := measurable_const
  positive _ := Matrix.PosSemidef.one
  integrable := integrable_const _
  normalized := by simp

theorem traceNorm_zero : traceNorm (0 : Matrix (Fin 1) (Fin 1) ℂ) = 0 := by
  simp [traceNorm]

theorem cq_self (μ : Measure (ℕ → unitRecord.Carrier)) (W : KeyWord (k + 1) → KeyWord (k + 1) → (ℕ → unitRecord.Carrier) → Matrix (Fin 1) (Fin 1) ℂ) :
    cqDistance W W μ = 0 := by
  simp [cqDistance, sub_self, traceNorm_zero]

/-- Trial `k`: `k + 1` copies of `Φ⁺`, `k + 1` key bits, error `0`. -/
noncomputable def trial (h : Density (positiveCopies phiPlus k)) :
    CompletedKeyTrial.{0} (positiveCopies phiPlus k) h (k + 1) where
  messages := unitRecord
  eveDim := 1
  purification := pur (copyDim 2 k)
  prepares := (pur_mul _).trans (positiveCopies_phiPlus k).symm
  referenceMeasure := (impl k).discussion.transcriptLaw
  sigmaFinite := inferInstance
  actual := keyDensity k
  completed := by
    refine ⟨fun _ => impl k, fun _ => Measure.AbsolutelyContinuous.rfl, ?_⟩
    have : (fun j : ℕ => cqDistance (fun a b => positiveEntryDensity (publicPurifiedEntries
        (impl k).discussion.probeLaw (impl k).discussion.sampler.publicRecord (impl k).protocol.completeReference
        (pur (copyDim 2 k)) a b) (impl k).discussion.transcriptLaw) (keyDensity k).block
        (impl k).discussion.transcriptLaw) = fun _ => 0 := by
      funext j
      have hb : (fun a b => positiveEntryDensity (publicPurifiedEntries
          (impl k).discussion.probeLaw (impl k).discussion.sampler.publicRecord (impl k).protocol.completeReference
          (pur (copyDim 2 k)) a b) (impl k).discussion.transcriptLaw) = (keyDensity k).block := by
        funext a b t
        exact output_eq k a b t
      rw [hb, cq_self]
    rw [this]
    exact tendsto_const_nhds
  ideal := eveDensity k

theorem trial_error (h : Density (positiveCopies phiPlus k)) : (trial k h).error = 0 := by
  change cqDistance (fun a b _ => idealBlock k a b)
    (fun a b t => idealFiniteBlocks ((eveDensity k).block t) a b) (impl k).discussion.transcriptLaw = 0
  exact cq_self k _ _

end Trial

/-! ## The scheme and the theorem -/

theorem phiPlus_density : Density phiPlus := by
  refine ⟨?_, ?_⟩
  · rw [phiPlus, ← pur_mul]; exact Matrix.posSemidef_self_mul_conjTranspose _
  · simp only [phiPlus, Matrix.trace, Matrix.diag, outer, Fintype.sum_prod_type]
    have : ∀ u : Fin 2, ∑ v : Fin 2, psi 2 (u, v) * star (psi 2 (u, v)) = (2 : ℂ)⁻¹ := by
      intro u
      rw [Finset.sum_eq_single u]
      · exact_mod_cast psi_normSq 2 u
      · intro v _ hv; simp [psi, Ne.symm hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    norm_num

/-- The scheme: trial `k` gives `k + 1` key bits from `k + 1` copies with error `0`. -/
noncomputable def scheme : CompletedKeyScheme.{0} phiPlus phiPlus_density where
  length k := k + 1
  trial k := trial k _

theorem scheme_secure : scheme.Secure := by
  unfold CompletedKeyScheme.Secure
  have : scheme.error = fun _ => 0 := funext fun k => trial_error k _
  rw [this]; exact tendsto_const_nhds

theorem scheme_lowerRate : scheme.lowerRate = 1 := by
  unfold CompletedKeyScheme.lowerRate
  have : (fun k => ((scheme.length k : ℕ) : ENNReal) / ((k + 1 : ℕ) : ENNReal)) = fun _ => 1 := by
    funext k
    change ((k + 1 : ℕ) : ENNReal) / ((k + 1 : ℕ) : ENNReal) = 1
    exact ENNReal.div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) (ENNReal.natCast_ne_top _)
  rw [this, Filter.liminf_const]

/-- **Non-vacuity of OpenAI's `distillableSecretKey`**: the maximally entangled two-qubit state has
distillable secret key at least one bit per copy, in OpenAI's own definitions. -/
theorem one_le_distillableSecretKey_phiPlus : 1 ≤ distillableSecretKey.{0} phiPlus phiPlus_density := by
  unfold distillableSecretKey
  exact le_sSup (Or.inr ⟨scheme, scheme_secure, scheme_lowerRate.symm⟩)

theorem distillableSecretKey_phiPlus_pos : 0 < distillableSecretKey.{0} phiPlus phiPlus_density :=
  lt_of_lt_of_le zero_lt_one one_le_distillableSecretKey_phiPlus

end TargetO.PPTKeyPos

#print axioms TargetO.PPTKeyPos.distillableSecretKey_phiPlus_pos
