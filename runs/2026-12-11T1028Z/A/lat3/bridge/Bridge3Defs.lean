import PaperDefs.P03
import Readings.Lat3A
import Readings.Lat3B

/-! # A5 paper 3 bridges: definitions only

Run 2026-12-11T1028Z (auditor). Paper 3 ("A converse of the dual attack, and a quantum equivalence of SIVP and LWE at
small noise rates"), Theorems A, B, C. The frozen statements (`PaperDefs/P03.lean`, `PaperDefs/Common/*` at
Anthropic's pin 6bb031d7) and the blind readings A, B (`runs/2026-12-11T0028Z/A/lat3/{A,B}/reading.lean`) state the
probabilities of a circuit (a distinguisher, an LWE solver) and of an algorithm (Theorem C) in their own machine
models. The bridges compare everything else: the readers' formulas are copied here with the circuit's acceptance or
success probability replaced by an arbitrary function, and an `rfl` lemma checks that the reader's own definition is
that formula at the reader's circuit. -/

open QL QL.Common QL.P03 Matrix MeasureTheory
open scoped ENNReal

namespace Bridge3

/-- A rational vector as a real vector. -/
def castv {n : ℕ} (d : Fin n → ℚ) : Fin n → ℝ := fun i => (d i : ℝ)

/-! ## Theorem A: the advantage at width `τ`, with the acceptance probability of each grid point given by `acc` -/

/-- Reader A's `advantageA` with `acc k` for `accept D (gridInput n p k)`. -/
noncomputable def advA (n p : ℕ) (B : Matrix (Fin n) (Fin n) ℚ) (τ : ℝ) (acc : (Fin n → Fin (2 ^ p)) → ℝ) : ℝ :=
  |(∑ k : Fin n → Fin (2 ^ p),
      (ReaderLat3A.nuN n τ {z | ∀ i, ReaderLat3A.gridRound p
        (Matrix.mulVec (ReaderLat3A.realMat B)⁻¹ z i) = (k i : ℕ)}).toReal * acc k)
    - ((2 : ℝ) ^ (n * p))⁻¹ * ∑ k : Fin n → Fin (2 ^ p), acc k|

theorem advA_eq (n p : ℕ) (B : Matrix (Fin n) (Fin n) ℚ) (τ : ℝ) (D : ReaderLat3A.Circuit) :
    ReaderLat3A.advantageA n p B τ D =
      advA n p B τ (fun k => ReaderLat3A.accept D (ReaderLat3A.gridInput n p k)) := rfl

/-- Reader B's `advantageAt` with `acc g` for `D.probOut (gridBits n p g) [true]`. -/
noncomputable def advB {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (p : ℕ) (τ2 : ℝ) (acc : (Fin n → ZMod (2 ^ p)) → ℝ) :
    ℝ :=
  |∑ g : Fin n → ZMod (2 ^ p), acc g *
      ((ReaderLat3B.nuWidth n τ2 {z | ∀ i, ReaderLat3B.gridRound p (((ReaderLat3B.ratMatR B)⁻¹ *ᵥ z) i) = g i}).toReal
        - 1 / ((2 : ℝ) ^ p) ^ n)|

theorem advB_eq {GS : ReaderLat3B.GateSet} {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (p : ℕ) (τ2 : ℝ)
    (D : ReaderLat3B.Circuit GS) :
    ReaderLat3B.advantageAt B p τ2 D = advB B p τ2 (fun g => D.probOut (ReaderLat3B.gridBits n p g) [true]) := rfl

/-! ## LWE samples (Theorems B and C) -/

/-- Reader B's instance (pairs `(a_i, j_i)` with `b_i = j_i 2^(-d)`) as frozen samples. -/
def toSamplesB {k m q d : ℕ} (inst : Fin m → (Fin k → ZMod q) × Fin (2 ^ d)) : Samples (ZMod q) (ZMod (2 ^ d)) m k :=
  (Matrix.of fun i => (inst i).1, fun i => (((inst i).2 : ℕ) : ZMod (2 ^ d)))

/-- Reader A's instance (`a_i` with entries in `[0, 2^ℓq)`, the truncated `b_i` as `j_i`) as frozen samples. -/
def toSamplesA {k m ℓq t : ℕ} (a : Fin m → Fin k → Fin (2 ^ ℓq)) (j : Fin m → Fin (2 ^ t)) :
    Samples (ZMod (2 ^ ℓq)) (ZMod (2 ^ t)) m k :=
  (Matrix.of fun i r => ((a i r : ℕ) : ZMod (2 ^ ℓq)), fun i => ((j i : ℕ) : ZMod (2 ^ t)))

/-- A vector with entries in `Fin q` as a vector over `ZMod q`. -/
def toZMod {k q : ℕ} (s : Fin k → Fin q) : Fin k → ZMod q := fun l => ((s l : ℕ) : ZMod q)

/-- Reader B's solver success with `succ inst s` for the probability that the answer to `inst` is `s`. -/
noncomputable def solverSuccessB (k m q d : ℕ) [NeZero q] (α : ℝ)
    (succ : (Fin m → (Fin k → ZMod q) × Fin (2 ^ d)) → (Fin k → ZMod q) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ s : Fin k → ZMod q, ((q : ℝ≥0∞) ^ k)⁻¹ * ∑ inst : Fin m → (Fin k → ZMod q) × Fin (2 ^ d),
    ReaderLat3B.lweInstWeight k m q d α s inst * succ inst s

theorem solverSuccessB_eq {GS : ReaderLat3B.GateSet} (k m q ℓq d : ℕ) [NeZero q] (α : ℝ)
    (D : ReaderLat3B.Circuit GS) :
    ReaderLat3B.solverSuccess k m q ℓq d α D = solverSuccessB k m q d α
      (fun inst s => ENNReal.ofReal (D.probOut (ReaderLat3B.encInst ℓq inst) (ReaderLat3B.secretBits ℓq s))) := rfl

/-- Reader B's acceptance probability on LWE samples, with `acc inst` for the circuit's. -/
noncomputable def accLWEB (k m q d : ℕ) [NeZero q] (α : ℝ)
    (acc : (Fin m → (Fin k → ZMod q) × Fin (2 ^ d)) → ℝ≥0∞) : ℝ :=
  (∑ s : Fin k → ZMod q, ((q : ℝ≥0∞) ^ k)⁻¹ * ∑ inst : Fin m → (Fin k → ZMod q) × Fin (2 ^ d),
    ReaderLat3B.lweInstWeight k m q d α s inst * acc inst).toReal

/-- Reader B's acceptance probability on uniform samples, with `acc inst` for the circuit's. -/
noncomputable def accUnifB (k m q d : ℕ) [NeZero q] (acc : (Fin m → (Fin k → ZMod q) × Fin (2 ^ d)) → ℝ≥0∞) : ℝ :=
  (∑ inst : Fin m → (Fin k → ZMod q) × Fin (2 ^ d), ReaderLat3B.unifInstWeight k m q d inst * acc inst).toReal

theorem accB_eq {GS : ReaderLat3B.GateSet} (k m q ℓq d : ℕ) [NeZero q] (α : ℝ) (D : ReaderLat3B.Circuit GS) :
    ReaderLat3B.accLWE k m q ℓq d α D =
        accLWEB k m q d α (fun inst => ENNReal.ofReal (D.probOut (ReaderLat3B.encInst ℓq inst) [true])) ∧
      ReaderLat3B.accUnif k m q ℓq d D =
        accUnifB k m q d (fun inst => ENNReal.ofReal (D.probOut (ReaderLat3B.encInst ℓq inst) [true])) :=
  ⟨rfl, rfl⟩

/-- Reader A's `lweSolverSuccess` with `succ a j s` for the probability that the circuit answers `s`. -/
noncomputable def solverSuccessA (k m ℓq : ℕ) (α : ℝ) (t : ℕ)
    (succ : (Fin m → Fin k → Fin (2 ^ ℓq)) → (Fin m → Fin (2 ^ t)) → (Fin k → Fin (2 ^ ℓq)) → ℝ) : ℝ :=
  ∑ s : Fin k → Fin (2 ^ ℓq), ∑ a : Fin m → Fin k → Fin (2 ^ ℓq), ∑ j : Fin m → Fin (2 ^ t),
    ((2 : ℝ) ^ (ℓq * k))⁻¹ * ((2 : ℝ) ^ (ℓq * k * m))⁻¹ *
      (∏ i, ReaderLat3A.truncProb α t (ReaderLat3A.innerModQ (a i) s) (j i)) * succ a j s

open Classical in
theorem solverSuccessA_eq (k m ℓq : ℕ) (α : ℝ) (t : ℕ) (W : ReaderLat3A.Circuit) :
    ReaderLat3A.lweSolverSuccess k m ℓq α t W = solverSuccessA k m ℓq α t (fun a j s =>
      ∑ o : Fin W.nOut → Bool, if ReaderLat3A.outIsSecret k ℓq o s then
        ReaderLat3A.outProb none W (ReaderLat3A.lweInput k m ℓq t a j) o else 0) := rfl

/-- Reader A's `lweAccept` with `acc a j` for the circuit's acceptance probability. -/
noncomputable def lweAcceptA (k m ℓq : ℕ) (α : ℝ) (t : ℕ) (acc : (Fin m → Fin k → Fin (2 ^ ℓq)) → (Fin m → Fin (2 ^ t)) → ℝ) : ℝ :=
  ∑ s : Fin k → Fin (2 ^ ℓq), ∑ a : Fin m → Fin k → Fin (2 ^ ℓq), ∑ j : Fin m → Fin (2 ^ t),
    ((2 : ℝ) ^ (ℓq * k))⁻¹ * ((2 : ℝ) ^ (ℓq * k * m))⁻¹ *
      (∏ i, ReaderLat3A.truncProb α t (ReaderLat3A.innerModQ (a i) s) (j i)) * acc a j

/-- Reader A's `uniformAccept` with `acc a j` for the circuit's acceptance probability. -/
noncomputable def uniformAcceptA (k m ℓq t : ℕ) (acc : (Fin m → Fin k → Fin (2 ^ ℓq)) → (Fin m → Fin (2 ^ t)) → ℝ) : ℝ :=
  ∑ a : Fin m → Fin k → Fin (2 ^ ℓq), ∑ j : Fin m → Fin (2 ^ t),
    ((2 : ℝ) ^ (ℓq * k * m))⁻¹ * ((2 : ℝ) ^ (t * m))⁻¹ * acc a j

theorem acceptA_eq (k m ℓq : ℕ) (α : ℝ) (t : ℕ) (W : ReaderLat3A.Circuit) :
    ReaderLat3A.lweAccept k m ℓq α t W =
        lweAcceptA k m ℓq α t (fun a j => ReaderLat3A.accept W (ReaderLat3A.lweInput k m ℓq t a j)) ∧
      ReaderLat3A.uniformAccept k m ℓq t W =
        uniformAcceptA k m ℓq t (fun a j => ReaderLat3A.accept W (ReaderLat3A.lweInput k m ℓq t a j)) :=
  ⟨rfl, rfl⟩

/-! ## Theorem C -/

/-- Reader A's sample `(a_i, j_i)` (entries in `Fin q`) as frozen samples. -/
def toSamplesC {k N q t : ℕ} (a : Fin N → Fin k → Fin q) (j : Fin N → Fin (2 ^ t)) :
    Samples (ZMod q) (ZMod (2 ^ t)) N k :=
  (Matrix.of fun i r => ((a i r : ℕ) : ZMod q), fun i => ((j i : ℕ) : ZMod (2 ^ t)))

/-- The columns of `A` (the `a_i`) with entries in `Fin q`, as reader A writes them. -/
def colsOf {k N q : ℕ} [NeZero q] (A : Matrix (Fin k) (Fin N) (ZMod q)) : Fin N → Fin k → Fin q :=
  fun i r => ⟨(A r i).val, ZMod.val_lt _⟩

/-- Reader A's conditional law `κ` of `z` given the `a_i`, as the frozen `Z` (rational vectors, given `A`). -/
noncomputable def ZofA {k N q : ℕ} [NeZero q] (κ : (Fin N → Fin k → Fin q) → PMF (Fin N → Fin N → ℤ))
    (A : Matrix (Fin k) (Fin N) (ZMod q)) : PMF (Fin N → RatVector N) :=
  (κ (colsOf A)).map fun z i j => (z i j : ℚ)

/-- Reader A's `failProbC` with `fail a j z` for the probability that the algorithm fails on the input. -/
noncomputable def failA (k N q t : ℕ) (α : ℝ) (s : Fin k → Fin q)
    (κ : (Fin N → Fin k → Fin q) → PMF (Fin N → Fin N → ℤ))
    (fail : (Fin N → Fin k → Fin q) → (Fin N → Fin (2 ^ t)) → (Fin N → Fin N → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ a : Fin N → Fin k → Fin q, ∑ j : Fin N → Fin (2 ^ t),
    ((q : ℝ≥0∞) ^ (k * N))⁻¹ *
      (∏ i, ReaderLat3A.nu1 α {e | ⌊Int.fract (ReaderLat3A.innerModQ (a i) s + e) * 2 ^ t⌋₊ = (j i : ℕ)}) *
      ∑' z, κ a z * fail a j z

theorem failA_eq (M : ReaderLat3A.Machine) (k N q t : ℕ) (α : ℝ) (s : Fin k → Fin q)
    (κ : (Fin N → Fin k → Fin q) → PMF (Fin N → Fin N → ℤ)) :
    ReaderLat3A.failProbC M k N q t α s κ = failA k N q t α s κ (fun a j z =>
      1 - ReaderLat3A.successProb M none (ReaderLat3A.inputC k N q t a j z) (ReaderLat3A.outputIsSecret k q s)) := rfl

/-- Reader B's sample on the outcome `(a0, e0)`: the rows `a_i`, and `b_i` truncated to `d` digits, as frozen samples. -/
noncomputable def sampleB {N k q : ℕ} [NeZero q] (d : ℕ) (s : Fin k → ZMod q) (a0 : Fin N → Fin k → ZMod q)
    (e0 : Fin N → ℝ) : Samples (ZMod q) (ZMod (2 ^ d)) N k :=
  (Matrix.of fun i r => a0 i r,
    fun j => ((ReaderLat3B.lweTrunc d ((((a0 j ⬝ᵥ s).val : ℕ) : ℝ) / q + e0 j) : ℕ) : ZMod (2 ^ d)))

/-- The law of `z` given `a = a0` (the point mass at `0` if `a = a0` has probability `0`). -/
noncomputable def condLawB {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {N k q : ℕ}
    (a : Ω → Fin N → Fin k → ZMod q) (z : Ω → Fin N → Fin N → ℤ) (a0 : Fin N → Fin k → ZMod q) :
    PMF (Fin N → Fin N → ℤ) :=
  PMF.weighted (fun t => P (a ⁻¹' {a0} ∩ z ⁻¹' {t})) 0

end Bridge3
