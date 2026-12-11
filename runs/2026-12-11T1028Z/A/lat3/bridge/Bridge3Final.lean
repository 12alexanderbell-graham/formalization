import Closure.Bridge3Basic
import Closure.Bridge3Grid
import Closure.Bridge3Sivp
import Closure.Bridge3LweA
import Closure.Bridge3LweB
import Closure.Bridge3CondB

/-! # A5 paper 3: definitional bridges between Anthropic's frozen definitions and readers A and B

Run 2026-12-11T1028Z (auditor). Assembled: each statement below is the text of `Bridge3Iface.lean`, elaborated
afresh and closed by the writers' theorem of the same name. Each statement says that a frozen notion of Theorems A, B, C of paper 3
(`PaperDefs/P03.lean`, `PaperDefs/Common/*` at Anthropic's pin 6bb031d7) is the same as the blind reader's notion of
the same printed object, for every circuit and algorithm (their acceptance and success probabilities enter as
arbitrary functions). A false statement here is a meaning gap between the frozen statement and the paper as read
blind. Direction needed by a closure (frozen ⇒ reading) is marked where a statement is one-sided. -/

open QL QL.Common QL.P03 Matrix MeasureTheory
open scoped ENNReal

namespace Bridge3Final

open Bridge3

/-! ## 1. Lattices, duals, short dual vectors (Theorem A), bounds -/

/-- Frozen `HasIndependentColumns` (ℚ-linearly independent columns) is the readers' `det B ≠ 0`. -/
theorem indep_det {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : HasIndependentColumns B ↔ B.det ≠ 0 := by
  apply Bridge3.indep_det <;> assumption

theorem lattice_A {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℝ) :
    WithLp.toLp 2 v ∈ latticeOf B ↔ v ∈ ReaderLat3A.latticeOf B := by
  apply Bridge3.lattice_A <;> assumption

theorem lattice_B {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℝ) :
    WithLp.toLp 2 v ∈ latticeOf B ↔ v ∈ ReaderLat3B.latticeSet B := by
  apply Bridge3.lattice_B <;> assumption

theorem dual_A {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℝ) :
    WithLp.toLp 2 v ∈ Euclid.dual (latticeOf B) ↔ v ∈ ReaderLat3A.dualLattice (ReaderLat3A.latticeOf B) := by
  apply Bridge3.dual_A <;> assumption

theorem dual_B {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℝ) :
    WithLp.toLp 2 v ∈ Euclid.dual (latticeOf B) ↔ v ∈ ReaderLat3B.dualSet B := by
  apply Bridge3.dual_B <;> assumption

theorem shortDual_A {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (r : ℝ) (d : RatVector n) :
    ShortDual B r d ↔ (castv d ∈ ReaderLat3A.dualLattice (ReaderLat3A.latticeOf B) ∧ castv d ≠ 0 ∧
      ReaderLat3A.eNorm (castv d) ≤ r) := by
  apply Bridge3.shortDual_A <;> assumption

theorem shortDual_B {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (r : ℝ) (d : RatVector n) :
    ShortDual B r d ↔ (castv d ∈ ReaderLat3B.dualSet B ∧ castv d ≠ 0 ∧ ReaderLat3B.euclid (castv d) ≤ r) := by
  apply Bridge3.shortDual_B <;> assumption

/-- Theorem A's bounds: the frozen norm bound (natural log) is the readers' (log base 2) with the constant `C ln 2`,
and the frozen number of calls is at most the readers' bound with the same constant (both readers use one `C` for the
norm and the calls). -/
theorem boundsA (C n : ℕ) (δ τ2 : ℚ) (hn : 1 ≤ n) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ((C * √n * Real.log (2 * n / δ) / √τ2 : ℝ) =
        ((C : ℝ) * Real.log 2) * Real.sqrt n * Real.logb 2 (2 * n / (δ : ℝ)) / Real.sqrt (τ2 : ℝ)) ∧
      ((⌊(C * n ^ 7 / δ * Real.log (2 * n / δ) ^ 3 : ℝ)⌋₊ : ℝ) ≤
        ((C : ℝ) * Real.log 2) * (n : ℝ) ^ 7 * (δ : ℝ)⁻¹ * (Real.logb 2 (2 * n / (δ : ℝ))) ^ 3) := by
  apply Bridge3.boundsA <;> assumption

/-- The success probability `1 - 2^(-n)` of Theorem B, as written by the frozen statement and by the readers. -/
theorem probB (n : ℕ) : (1 - 2⁻¹ ^ n : ℝ) = 1 - (2 : ℝ) ^ (-(n : ℝ)) := by
  apply Bridge3.probB <;> assumption

/-- The input bits of a distinguisher: reader B's `gridBits` are the frozen `digits` (lowest digit first). -/
theorem digits_B {n p : ℕ} (g : Fin n → ZMod (2 ^ p)) : ReaderLat3B.gridBits n p g = digits p g := by
  apply Bridge3.digits_B <;> assumption

/-- Reader A writes each coordinate highest digit first: its qubit `pos` holds the frozen bit at the reversed position
of the same block. -/
theorem digits_A {n p : ℕ} (k : Fin n → Fin (2 ^ p)) (pos : ℕ) (h : pos < n * p) :
    ReaderLat3A.gridInput n p k pos =
      (digits p (fun i => ((k i : ℕ) : ZMod (2 ^ p)))).getD (pos / p * p + (p - 1 - pos % p)) false := by
  apply Bridge3.digits_A <;> assumption

/-! ## 2. Theorem A: Gaussian noise modulo the lattice and the advantage at width `τ` -/

theorem gauss_A (n : ℕ) (τ : ℝ) (hτ : 0 < τ) : ReaderLat3A.nuN n τ = Measure.pi fun _ : Fin n => realGaussian τ := by
  apply Bridge3.gauss_A <;> assumption

theorem gauss_B (n : ℕ) (τ2 : ℝ) (hτ2 : 0 ≤ τ2) :
    ReaderLat3B.nuWidth n τ2 = Measure.pi fun _ : Fin n => realGaussian √τ2 := by
  apply Bridge3.gauss_B <;> assumption

/-- The frozen advantage of a test `f` of the grid points (the frozen `circuitAdvantage D (digits p)` is this with
`f = circuitAnswer D (digits p)`) is reader A's advantage with the same acceptance probabilities. -/
theorem adv_A {n p : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (τ : ℝ) (hτ : 0 < τ) (f : (Fin n → ZMod (2 ^ p)) → PMF Bool) :
    Cryptography.testAdvantage f (noiseModLattice B p τ) (uniformLaw _) =
      advA n p B τ (fun k => Cryptography.acceptProbability (f fun i => ((k i : ℕ) : ZMod (2 ^ p)))) := by
  apply Bridge3.adv_A <;> assumption

theorem adv_B {n p : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (τ2 : ℝ) (hτ2 : 0 < τ2)
    (f : (Fin n → ZMod (2 ^ p)) → PMF Bool) :
    Cryptography.testAdvantage f (noiseModLattice B p √τ2) (uniformLaw _) =
      advB B p τ2 (fun g => Cryptography.acceptProbability (f g)) := by
  apply Bridge3.adv_B <;> assumption

/-! ## 3. SIVP, the q-ary lattice `Λ^⊥(A)` (Theorems B and C) -/

/-- The frozen successive minimum `λ_n` (span of short vectors of dimension `n`) is reader A's `λ_n` (`n` independent
short vectors), for every subgroup of `ℝ^n`. -/
theorem succMin_A {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    Euclid.successiveMinimum L n = ReaderLat3A.lambdaLast {v | WithLp.toLp 2 v ∈ L} := by
  apply Bridge3.succMin_A <;> assumption

theorem succMin_B {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    Euclid.successiveMinimum L n = ReaderLat3B.lambdaN {v | WithLp.toLp 2 v ∈ L} := by
  apply Bridge3.succMin_B <;> assumption

theorem sivp_A {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (γ : ℝ) (z : Fin n → RatVector n) :
    IsSIVP γ (latticeOf B) z ↔
      ReaderLat3A.IsSIVPSolution (ReaderLat3A.latticeOf B) γ (fun i j => (z i j : ℝ)) := by
  apply Bridge3.sivp_A <;> assumption

theorem sivp_B {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (γ : ℝ) (z : Fin n → RatVector n) :
    IsSIVP γ (latticeOf B) z ↔ ReaderLat3B.IsSIVPSol (ReaderLat3B.latticeSet B) γ (fun i j => (z i j : ℝ)) := by
  apply Bridge3.sivp_B <;> assumption

theorem kernel_A {k N q : ℕ} [NeZero q] (A : Matrix (Fin k) (Fin N) (ZMod q)) (v : Fin N → ℝ) :
    WithLp.toLp 2 v ∈ kernelLattice A ↔ v ∈ ReaderLat3A.qaryPerp (colsOf A) := by
  apply Bridge3.kernel_A <;> assumption

theorem kernel_B {k N q : ℕ} (A : Matrix (Fin k) (Fin N) (ZMod q)) (v : Fin N → ℝ) :
    WithLp.toLp 2 v ∈ kernelLattice A ↔ v ∈ ReaderLat3B.qaryLattice A := by
  apply Bridge3.kernel_B <;> assumption

/-- Theorem C: an integer solution of SIVP for `Λ^⊥(A)`, frozen (rational vectors) and as reader A states it. -/
theorem sivpKernel_A {k N q : ℕ} [NeZero q] (A : Matrix (Fin k) (Fin N) (ZMod q)) (γ : ℝ) (z : Fin N → Fin N → ℤ) :
    IsSIVP γ (kernelLattice A) (fun i j => (z i j : ℚ)) ↔
      ReaderLat3A.IsSIVPSolution (ReaderLat3A.qaryPerp (colsOf A)) γ (fun i l => (z i l : ℝ)) := by
  apply Bridge3.sivpKernel_A <;> assumption

theorem sivpKernel_B {k N q : ℕ} (A : Matrix (Fin k) (Fin N) (ZMod q)) (γ : ℝ) (z : Fin N → Fin N → ℤ) :
    IsSIVP γ (kernelLattice A) (fun i j => (z i j : ℚ)) ↔
      ReaderLat3B.IsSIVPSol (ReaderLat3B.qaryLattice A) γ (fun i j => ((z i j : ℤ) : ℝ)) := by
  apply Bridge3.sivpKernel_B <;> assumption

/-- The frozen solutions for `Λ^⊥(A)` are integer vectors, so the readers lose nothing by taking `z ∈ (ℤ^N)^N`. -/
theorem kernel_integral {k N q : ℕ} (A : Matrix (Fin k) (Fin N) (ZMod q)) (γ : ℝ) (z : Fin N → RatVector N)
    (h : IsSIVP γ (kernelLattice A) z) : ∀ i j, (z i j).den = 1 := by
  apply Bridge3.kernel_integral <;> assumption

/-! ## 4. LWE samples, δ-solvers and δ-distinguishers (Theorem B), for every answer law of the circuit -/

theorem lweAt_B {k m q d : ℕ} [NeZero q] (α : ℝ) (s : Fin k → ZMod q) (inst : Fin m → (Fin k → ZMod q) × Fin (2 ^ d)) :
    lweTorusAt m q d α s (toSamplesB inst) = ReaderLat3B.lweInstWeight k m q d α s inst := by
  apply Bridge3.lweAt_B <;> assumption

theorem unif_B {k m q d : ℕ} [NeZero q] (inst : Fin m → (Fin k → ZMod q) × Fin (2 ^ d)) :
    (uniformLaw (Samples (ZMod q) (ZMod (2 ^ d)) m k)) (toSamplesB inst) = ReaderLat3B.unifInstWeight k m q d inst := by
  apply Bridge3.unif_B <;> assumption

/-- The frozen success of a solver (`RandomFunction.finds`, as in the frozen `AttacksLWE`) is reader B's. -/
theorem finds_B {k m q d : ℕ} [NeZero q] (α : ℝ)
    (W : RandomFunction (Samples (ZMod q) (ZMod (2 ^ d)) m k) fun _ => Fin k → ZMod q) :
    ENNReal.ofReal (W.finds (uniformLaw _) (lweTorusAt m q d α)) =
      solverSuccessB k m q d α (fun inst s => W (toSamplesB inst) (some s)) := by
  apply Bridge3.finds_B <;> assumption

/-- The frozen advantage of a test (as in the frozen `AttacksLWE`) is reader B's. -/
theorem advLWE_B {k m q d : ℕ} [NeZero q] (α : ℝ) (T : Samples (ZMod q) (ZMod (2 ^ d)) m k → PMF Bool) :
    Cryptography.testAdvantage T (lweTorus k m q d α) (uniformLaw _) =
      |accLWEB k m q d α (fun inst => T (toSamplesB inst) true) - accUnifB k m q d (fun inst => T (toSamplesB inst) true)| := by
  apply Bridge3.advLWE_B <;> assumption

theorem lweAt_A {k m ℓq t : ℕ} (α : ℝ) (hα : 0 < α) (s : Fin k → Fin (2 ^ ℓq)) (a : Fin m → Fin k → Fin (2 ^ ℓq))
    (j : Fin m → Fin (2 ^ t)) :
    (lweTorusAt m (2 ^ ℓq) t α (toZMod s) (toSamplesA a j)).toReal =
      ((2 : ℝ) ^ (ℓq * k * m))⁻¹ * ∏ i, ReaderLat3A.truncProb α t (ReaderLat3A.innerModQ (a i) s) (j i) := by
  apply Bridge3.lweAt_A <;> assumption

theorem finds_A {k m ℓq t : ℕ} (α : ℝ) (hα : 0 < α)
    (W : RandomFunction (Samples (ZMod (2 ^ ℓq)) (ZMod (2 ^ t)) m k) fun _ => Fin k → ZMod (2 ^ ℓq)) :
    W.finds (uniformLaw _) (lweTorusAt m (2 ^ ℓq) t α) =
      solverSuccessA k m ℓq α t (fun a j s => (W (toSamplesA a j) (some (toZMod s))).toReal) := by
  apply Bridge3.finds_A <;> assumption

theorem advLWE_A {k m ℓq t : ℕ} (α : ℝ) (hα : 0 < α) (T : Samples (ZMod (2 ^ ℓq)) (ZMod (2 ^ t)) m k → PMF Bool) :
    Cryptography.testAdvantage T (lweTorus k m (2 ^ ℓq) t α) (uniformLaw _) =
      |lweAcceptA k m ℓq α t (fun a j => (T (toSamplesA a j) true).toReal) -
        uniformAcceptA k m ℓq t (fun a j => (T (toSamplesA a j) true).toReal)| := by
  apply Bridge3.advLWE_A <;> assumption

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
  apply Bridge3.failC_A <;> assumption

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
  apply Bridge3.failC_B <;> assumption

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
  apply Bridge3.condSIVP_B <;> assumption

end Bridge3Final

#print axioms Bridge3Final.indep_det
#print axioms Bridge3Final.lattice_A
#print axioms Bridge3Final.lattice_B
#print axioms Bridge3Final.dual_A
#print axioms Bridge3Final.dual_B
#print axioms Bridge3Final.shortDual_A
#print axioms Bridge3Final.shortDual_B
#print axioms Bridge3Final.boundsA
#print axioms Bridge3Final.probB
#print axioms Bridge3Final.digits_B
#print axioms Bridge3Final.digits_A
#print axioms Bridge3Final.gauss_A
#print axioms Bridge3Final.gauss_B
#print axioms Bridge3Final.adv_A
#print axioms Bridge3Final.adv_B
#print axioms Bridge3Final.succMin_A
#print axioms Bridge3Final.succMin_B
#print axioms Bridge3Final.sivp_A
#print axioms Bridge3Final.sivp_B
#print axioms Bridge3Final.kernel_A
#print axioms Bridge3Final.kernel_B
#print axioms Bridge3Final.sivpKernel_A
#print axioms Bridge3Final.sivpKernel_B
#print axioms Bridge3Final.kernel_integral
#print axioms Bridge3Final.lweAt_B
#print axioms Bridge3Final.unif_B
#print axioms Bridge3Final.finds_B
#print axioms Bridge3Final.advLWE_B
#print axioms Bridge3Final.lweAt_A
#print axioms Bridge3Final.finds_A
#print axioms Bridge3Final.advLWE_A
#print axioms Bridge3Final.failC_A
#print axioms Bridge3Final.failC_B
#print axioms Bridge3Final.condSIVP_B
