import Closure.Bridge3Defs

/-! # A5 paper 3: definitional bridges between Anthropic's frozen definitions and readers A and B

Run 2026-12-11T1028Z (auditor). Each statement says that a frozen notion of Theorems A, B, C of paper 3
(`PaperDefs/P03.lean`, `PaperDefs/Common/*` at Anthropic's pin 6bb031d7) is the same as the blind reader's notion of
the same printed object, for every circuit and algorithm (their acceptance and success probabilities enter as
arbitrary functions). A false statement here is a meaning gap between the frozen statement and the paper as read
blind. Direction needed by a closure (frozen ⇒ reading) is marked where a statement is one-sided. -/

open QL QL.Common QL.P03 Matrix MeasureTheory
open scoped ENNReal

namespace Bridge3

/-! ## 1. Lattices, duals, short dual vectors (Theorem A), bounds -/

/-- Frozen `HasIndependentColumns` (ℚ-linearly independent columns) is the readers' `det B ≠ 0`. -/
theorem indep_det {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : HasIndependentColumns B ↔ B.det ≠ 0 := by
  sorry

theorem lattice_A {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℝ) :
    WithLp.toLp 2 v ∈ latticeOf B ↔ v ∈ ReaderLat3A.latticeOf B := by
  sorry

theorem lattice_B {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℝ) :
    WithLp.toLp 2 v ∈ latticeOf B ↔ v ∈ ReaderLat3B.latticeSet B := by
  sorry

theorem dual_A {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℝ) :
    WithLp.toLp 2 v ∈ Euclid.dual (latticeOf B) ↔ v ∈ ReaderLat3A.dualLattice (ReaderLat3A.latticeOf B) := by
  sorry

theorem dual_B {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℝ) :
    WithLp.toLp 2 v ∈ Euclid.dual (latticeOf B) ↔ v ∈ ReaderLat3B.dualSet B := by
  sorry

theorem shortDual_A {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (r : ℝ) (d : RatVector n) :
    ShortDual B r d ↔ (castv d ∈ ReaderLat3A.dualLattice (ReaderLat3A.latticeOf B) ∧ castv d ≠ 0 ∧
      ReaderLat3A.eNorm (castv d) ≤ r) := by
  sorry

theorem shortDual_B {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (r : ℝ) (d : RatVector n) :
    ShortDual B r d ↔ (castv d ∈ ReaderLat3B.dualSet B ∧ castv d ≠ 0 ∧ ReaderLat3B.euclid (castv d) ≤ r) := by
  sorry

/-- Theorem A's bounds: the frozen norm bound (natural log) is the readers' (log base 2) with the constant `C ln 2`,
and the frozen number of calls is at most the readers' bound with the same constant (both readers use one `C` for the
norm and the calls). -/
theorem boundsA (C n : ℕ) (δ τ2 : ℚ) (hn : 1 ≤ n) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ((C * √n * Real.log (2 * n / δ) / √τ2 : ℝ) =
        ((C : ℝ) * Real.log 2) * Real.sqrt n * Real.logb 2 (2 * n / (δ : ℝ)) / Real.sqrt (τ2 : ℝ)) ∧
      ((⌊(C * n ^ 7 / δ * Real.log (2 * n / δ) ^ 3 : ℝ)⌋₊ : ℝ) ≤
        ((C : ℝ) * Real.log 2) * (n : ℝ) ^ 7 * (δ : ℝ)⁻¹ * (Real.logb 2 (2 * n / (δ : ℝ))) ^ 3) := by
  sorry

/-- The success probability `1 - 2^(-n)` of Theorem B, as written by the frozen statement and by the readers. -/
theorem probB (n : ℕ) : (1 - 2⁻¹ ^ n : ℝ) = 1 - (2 : ℝ) ^ (-(n : ℝ)) := by
  sorry

/-- The input bits of a distinguisher: reader B's `gridBits` are the frozen `digits` (lowest digit first). -/
theorem digits_B {n p : ℕ} (g : Fin n → ZMod (2 ^ p)) : ReaderLat3B.gridBits n p g = digits p g := by
  sorry

/-- Reader A writes each coordinate highest digit first: its qubit `pos` holds the frozen bit at the reversed position
of the same block. -/
theorem digits_A {n p : ℕ} (k : Fin n → Fin (2 ^ p)) (pos : ℕ) (h : pos < n * p) :
    ReaderLat3A.gridInput n p k pos =
      (digits p (fun i => ((k i : ℕ) : ZMod (2 ^ p)))).getD (pos / p * p + (p - 1 - pos % p)) false := by
  sorry

/-! ## 2. Theorem A: Gaussian noise modulo the lattice and the advantage at width `τ` -/

theorem gauss_A (n : ℕ) (τ : ℝ) (hτ : 0 < τ) : ReaderLat3A.nuN n τ = Measure.pi fun _ : Fin n => realGaussian τ := by
  sorry

theorem gauss_B (n : ℕ) (τ2 : ℝ) (hτ2 : 0 ≤ τ2) :
    ReaderLat3B.nuWidth n τ2 = Measure.pi fun _ : Fin n => realGaussian √τ2 := by
  sorry

/-- The frozen advantage of a test `f` of the grid points (the frozen `circuitAdvantage D (digits p)` is this with
`f = circuitAnswer D (digits p)`) is reader A's advantage with the same acceptance probabilities. -/
theorem adv_A {n p : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (τ : ℝ) (hτ : 0 < τ) (f : (Fin n → ZMod (2 ^ p)) → PMF Bool) :
    Cryptography.testAdvantage f (noiseModLattice B p τ) (uniformLaw _) =
      advA n p B τ (fun k => Cryptography.acceptProbability (f fun i => ((k i : ℕ) : ZMod (2 ^ p)))) := by
  sorry

theorem adv_B {n p : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (τ2 : ℝ) (hτ2 : 0 < τ2)
    (f : (Fin n → ZMod (2 ^ p)) → PMF Bool) :
    Cryptography.testAdvantage f (noiseModLattice B p √τ2) (uniformLaw _) =
      advB B p τ2 (fun g => Cryptography.acceptProbability (f g)) := by
  sorry

/-! ## 3. SIVP, the q-ary lattice `Λ^⊥(A)` (Theorems B and C) -/

/-- The frozen successive minimum `λ_n` (span of short vectors of dimension `n`) is reader A's `λ_n` (`n` independent
short vectors), for every subgroup of `ℝ^n`. -/
theorem succMin_A {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    Euclid.successiveMinimum L n = ReaderLat3A.lambdaLast {v | WithLp.toLp 2 v ∈ L} := by
  sorry

theorem succMin_B {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    Euclid.successiveMinimum L n = ReaderLat3B.lambdaN {v | WithLp.toLp 2 v ∈ L} := by
  sorry

theorem sivp_A {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (γ : ℝ) (z : Fin n → RatVector n) :
    IsSIVP γ (latticeOf B) z ↔
      ReaderLat3A.IsSIVPSolution (ReaderLat3A.latticeOf B) γ (fun i j => (z i j : ℝ)) := by
  sorry

theorem sivp_B {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (γ : ℝ) (z : Fin n → RatVector n) :
    IsSIVP γ (latticeOf B) z ↔ ReaderLat3B.IsSIVPSol (ReaderLat3B.latticeSet B) γ (fun i j => (z i j : ℝ)) := by
  sorry

theorem kernel_A {k N q : ℕ} [NeZero q] (A : Matrix (Fin k) (Fin N) (ZMod q)) (v : Fin N → ℝ) :
    WithLp.toLp 2 v ∈ kernelLattice A ↔ v ∈ ReaderLat3A.qaryPerp (colsOf A) := by
  sorry

theorem kernel_B {k N q : ℕ} (A : Matrix (Fin k) (Fin N) (ZMod q)) (v : Fin N → ℝ) :
    WithLp.toLp 2 v ∈ kernelLattice A ↔ v ∈ ReaderLat3B.qaryLattice A := by
  sorry

/-- Theorem C: an integer solution of SIVP for `Λ^⊥(A)`, frozen (rational vectors) and as reader A states it. -/
theorem sivpKernel_A {k N q : ℕ} [NeZero q] (A : Matrix (Fin k) (Fin N) (ZMod q)) (γ : ℝ) (z : Fin N → Fin N → ℤ) :
    IsSIVP γ (kernelLattice A) (fun i j => (z i j : ℚ)) ↔
      ReaderLat3A.IsSIVPSolution (ReaderLat3A.qaryPerp (colsOf A)) γ (fun i l => (z i l : ℝ)) := by
  sorry

theorem sivpKernel_B {k N q : ℕ} (A : Matrix (Fin k) (Fin N) (ZMod q)) (γ : ℝ) (z : Fin N → Fin N → ℤ) :
    IsSIVP γ (kernelLattice A) (fun i j => (z i j : ℚ)) ↔
      ReaderLat3B.IsSIVPSol (ReaderLat3B.qaryLattice A) γ (fun i j => ((z i j : ℤ) : ℝ)) := by
  sorry

/-- The frozen solutions for `Λ^⊥(A)` are integer vectors, so the readers lose nothing by taking `z ∈ (ℤ^N)^N`. -/
theorem kernel_integral {k N q : ℕ} (A : Matrix (Fin k) (Fin N) (ZMod q)) (γ : ℝ) (z : Fin N → RatVector N)
    (h : IsSIVP γ (kernelLattice A) z) : ∀ i j, (z i j).den = 1 := by
  sorry

/-! ## 4. LWE samples, δ-solvers and δ-distinguishers (Theorem B), for every answer law of the circuit -/

theorem lweAt_B {k m q d : ℕ} [NeZero q] (α : ℝ) (s : Fin k → ZMod q) (inst : Fin m → (Fin k → ZMod q) × Fin (2 ^ d)) :
    lweTorusAt m q d α s (toSamplesB inst) = ReaderLat3B.lweInstWeight k m q d α s inst := by
  sorry

theorem unif_B {k m q d : ℕ} [NeZero q] (inst : Fin m → (Fin k → ZMod q) × Fin (2 ^ d)) :
    (uniformLaw (Samples (ZMod q) (ZMod (2 ^ d)) m k)) (toSamplesB inst) = ReaderLat3B.unifInstWeight k m q d inst := by
  sorry

/-- The frozen success of a solver (`RandomFunction.finds`, as in the frozen `AttacksLWE`) is reader B's. -/
theorem finds_B {k m q d : ℕ} [NeZero q] (α : ℝ)
    (W : RandomFunction (Samples (ZMod q) (ZMod (2 ^ d)) m k) fun _ => Fin k → ZMod q) :
    ENNReal.ofReal (W.finds (uniformLaw _) (lweTorusAt m q d α)) =
      solverSuccessB k m q d α (fun inst s => W (toSamplesB inst) (some s)) := by
  sorry

/-- The frozen advantage of a test (as in the frozen `AttacksLWE`) is reader B's. -/
theorem advLWE_B {k m q d : ℕ} [NeZero q] (α : ℝ) (T : Samples (ZMod q) (ZMod (2 ^ d)) m k → PMF Bool) :
    Cryptography.testAdvantage T (lweTorus k m q d α) (uniformLaw _) =
      |accLWEB k m q d α (fun inst => T (toSamplesB inst) true) - accUnifB k m q d (fun inst => T (toSamplesB inst) true)| := by
  sorry

theorem lweAt_A {k m ℓq t : ℕ} (α : ℝ) (hα : 0 < α) (s : Fin k → Fin (2 ^ ℓq)) (a : Fin m → Fin k → Fin (2 ^ ℓq))
    (j : Fin m → Fin (2 ^ t)) :
    (lweTorusAt m (2 ^ ℓq) t α (toZMod s) (toSamplesA a j)).toReal =
      ((2 : ℝ) ^ (ℓq * k * m))⁻¹ * ∏ i, ReaderLat3A.truncProb α t (ReaderLat3A.innerModQ (a i) s) (j i) := by
  sorry

theorem finds_A {k m ℓq t : ℕ} (α : ℝ) (hα : 0 < α)
    (W : RandomFunction (Samples (ZMod (2 ^ ℓq)) (ZMod (2 ^ t)) m k) fun _ => Fin k → ZMod (2 ^ ℓq)) :
    W.finds (uniformLaw _) (lweTorusAt m (2 ^ ℓq) t α) =
      solverSuccessA k m ℓq α t (fun a j s => (W (toSamplesA a j) (some (toZMod s))).toReal) := by
  sorry

theorem advLWE_A {k m ℓq t : ℕ} (α : ℝ) (hα : 0 < α) (T : Samples (ZMod (2 ^ ℓq)) (ZMod (2 ^ t)) m k → PMF Bool) :
    Cryptography.testAdvantage T (lweTorus k m (2 ^ ℓq) t α) (uniformLaw _) =
      |lweAcceptA k m ℓq α t (fun a j => (T (toSamplesA a j) true).toReal) -
        uniformAcceptA k m ℓq t (fun a j => (T (toSamplesA a j) true).toReal)| := by
  sorry

/-! ## 5. Theorem C: the failure probability, for every deterministic decoder `g` -/

/-- Reader A: with the frozen `Z` built from reader A's conditional law `κ`, the frozen failure probability of `g` is
reader A's. -/
theorem failC_A {k N q t : ℕ} [NeZero q] (α : ℝ) (hα : 0 < α) (s : Fin k → Fin q)
    (κ : (Fin N → Fin k → Fin q) → PMF (Fin N → Fin N → ℤ))
    (g : Samples (ZMod q) (ZMod (2 ^ t)) N k × (Fin N → RatVector N) → Fin k → ZMod q) :
    ENNReal.ofReal (1 - ((lweTorusAt N q t α (toZMod s)).bind fun x =>
        (ZofA κ x.1ᵀ).map fun z => g (x, z)).prob {toZMod s}) =
      failA k N q t α s κ (fun a j z =>
        if g (toSamplesC a j, fun i l => (z i l : ℚ)) = toZMod s then 0 else 1) := by
  sorry

/-- Reader B: on any probability space with reader B's hypotheses (uniform `a`, i.i.d. Gaussian errors independent
of `a`, `z` conditionally independent of the errors given `a`), the probability that `g` fails is the frozen failure
probability with `Z` the conditional law of `z` given the `a_i`. -/
theorem failC_B {N k q d : ℕ} [NeZero q] (α : ℝ) (s : Fin k → ZMod q) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (a : Ω → Fin N → Fin k → ZMod q) (e : Ω → Fin N → ℝ) (z : Ω → Fin N → Fin N → ℤ)
    (ha : Measurable a) (he : Measurable e) (hz : Measurable z)
    (hae : ∀ (a0 : Fin N → Fin k → ZMod q) (S : Set (Fin N → ℝ)), MeasurableSet S →
      P (a ⁻¹' {a0} ∩ e ⁻¹' S) =
        (((q : ℝ≥0∞) ^ k) ^ N)⁻¹ * (Measure.pi fun _ : Fin N => ReaderLat3B.noiseMeasure α) S)
    (hci : ∀ (a0 : Fin N → Fin k → ZMod q) (T : Set (Fin N → Fin N → ℤ)) (S : Set (Fin N → ℝ)), MeasurableSet S →
      P (a ⁻¹' {a0} ∩ z ⁻¹' T ∩ e ⁻¹' S) * P (a ⁻¹' {a0}) =
        P (a ⁻¹' {a0} ∩ z ⁻¹' T) * P (a ⁻¹' {a0} ∩ e ⁻¹' S))
    (g : Samples (ZMod q) (ZMod (2 ^ d)) N k × (Fin N → Fin N → ℤ) → Fin k → ZMod q) :
    P {ω | g (sampleB d s (a ω) (e ω), z ω) ≠ s} =
      ENNReal.ofReal (1 - ((lweTorusAt N q d α s).bind fun x =>
        (condLawB P a z (fun i => x.1 i)).map fun t => g (x, t)).prob {s}) := by
  sorry

/-- Reader B's "almost surely a solution" gives the frozen hypothesis on the support of the conditional law, for every
`A` (each value of `a` has probability `q^(-kN) > 0`). -/
theorem condSIVP_B {N k q : ℕ} [NeZero q] (α γ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (a : Ω → Fin N → Fin k → ZMod q) (e : Ω → Fin N → ℝ) (z : Ω → Fin N → Fin N → ℤ)
    (ha : Measurable a) (hz : Measurable z)
    (hae : ∀ (a0 : Fin N → Fin k → ZMod q) (S : Set (Fin N → ℝ)), MeasurableSet S →
      P (a ⁻¹' {a0} ∩ e ⁻¹' S) =
        (((q : ℝ≥0∞) ^ k) ^ N)⁻¹ * (Measure.pi fun _ : Fin N => ReaderLat3B.noiseMeasure α) S)
    (hs : ∀ᵐ ω ∂P, ReaderLat3B.IsSIVPSol (ReaderLat3B.qaryLattice (Matrix.of fun r j => a ω j r)) γ
      (fun i j => ((z ω i j : ℤ) : ℝ))) :
    ∀ a0, ∀ t ∈ (condLawB P a z a0).support,
      ReaderLat3B.IsSIVPSol (ReaderLat3B.qaryLattice (Matrix.of fun r j => a0 j r)) γ (fun i j => ((t i j : ℤ) : ℝ)) := by
  sorry

end Bridge3
