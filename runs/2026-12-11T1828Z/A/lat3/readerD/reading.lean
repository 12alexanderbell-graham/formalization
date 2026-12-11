import Mathlib

/-
  Blind reading D of Theorem C of
  "A converse of the dual attack, and a quantum equivalence of SIVP and LWE at small
   noise rates" (Anthropic, Nov 2026), formal-math project `lattices`, paper 3.

  Theorem C (Reduction from search LWE to approximate SIVP), excerpt p.53-54:

    "There are an absolute constant C and a classical polynomial-time algorithm with the
     following property. Let N ≥ C, 1 ≤ k ≤ (3/4)N and q ≥ 2 be integers with
     q^{k/N} ≥ C√N and log q ≤ 2^N, let α>0, γ≥1 and ε∈(0,1), and suppose that
          1/α ≥ C γ √(N ln(N/ε)) q^{k/N}.
     Let (a_i,b_i)_{i≤N} be an instance of LWE_{k,N,q,α} with an arbitrary secret, in which
     the numbers b_i are truncated to at least log(CN/α) binary digits, and let A ∈ ℤ_q^{k×N}
     be the matrix with columns a_1,…,a_N. Let z_1,…,z_N be a solution of SIVP_γ for the
     q-ary lattice Λ⊥(A) = {z ∈ ℤ^N : A z = 0}, and suppose that (z_1,…,z_N) is conditionally
     independent of the errors of the instance given A. Given the instance and z_1,…,z_N, the
     algorithm finds the secret, except with probability ε + 2^{−N/8} over the instance and
     z_1,…,z_N."

  This file states Theorem C as `reading_thm_C := sorry`.  It is a *reading*: the statement
  is what is checked for faithfulness, the proof is omitted.  The long comment block at the
  bottom records every modelling choice, ambiguity, hygiene check and junk-value check.
-/

namespace ReaderLat3D

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal NNReal

/-! ## The fixed classical machine model and encodings

A "classical polynomial-time algorithm" is a *finite object fixed before the input*: a
program, i.e. a bit string `prog : List Bool`.  Its behaviour is given by one fixed
deterministic step-counting evaluator `exec` (a standard universal classical machine such as
a RAM / multi-tape Turing machine): `exec prog input = (output, steps)`.  `output` is the bit
string the program prints, `steps` is the number of elementary steps it takes.  `exec` is a
single opaque constant, fixed once and for all, *before* any program or input — so the
program cannot be "an arbitrary function of the input": its only influence on the output is
through this one fixed semantics applied to `(prog, input)`. -/

opaque exec : List Bool → List Bool → (List Bool × ℕ)

/-- The input presented to the algorithm: the dimensions, the matrix `A` (its columns are the
`a_i`), the truncated right-hand sides `b_i = bnum i / 2^(bden i)` (a dyadic rational — a
*finite* object, with `bden i` the number of binary digits kept), and the SIVP solution `z`.
The secret and the Gaussian errors are NOT part of the input. -/
structure InputData where
  N : ℕ
  k : ℕ
  q : ℕ
  A : Fin N → Fin k → ZMod q
  bnum : Fin N → ℤ
  bden : Fin N → ℕ
  z : Fin N → Fin N → ℤ

/-- The fixed convention for presenting an input to the machine as one bit string.  It is
assumed self-delimiting, hence injective: the concatenated pieces (dimensions, each `a_i`,
each dyadic `b_i`, each `z_i`) can be recovered, so distinct instances never collide and the
model is not spuriously too weak. -/
opaque encodeInput : InputData → List Bool

axiom encodeInput_injective : Function.Injective encodeInput

/-- The fixed convention for reading the algorithm's output as a candidate secret in
`(ZMod q)^k`.  Injective, so "`output = encodeSecret k q s`" genuinely means the algorithm
identified `s`. -/
opaque encodeSecret (k q : ℕ) (s : Fin k → ZMod q) : List Bool

axiom encodeSecret_injective (k q : ℕ) : Function.Injective (encodeSecret k q)

/-- A program runs in polynomial time: there is a polynomial bound (fixed with the program,
independent of the input) on the step count `exec prog input).2`, polynomial in the *bit
length* of the input `input.length`.  This is the paper's convention (§1.2, §1.1): running
time polynomial in the bit length of the input. -/
def PolyTime (prog : List Bool) : Prop :=
  ∃ a b : ℕ, ∀ input : List Bool, (exec prog input).2 ≤ a * (input.length + 1) ^ b + a

/-! ## The q-ary lattice Λ⊥(A) and SIVP_γ -/

/-- Euclidean embedding `ℝ^N` (sup-norm `Fin N → ℝ`) → `EuclideanSpace ℝ (Fin N)`, so that
`‖·‖` below is the Euclidean (ℓ²) norm, as the paper requires. -/
noncomputable def toEuclid {N : ℕ} (x : Fin N → ℝ) : EuclideanSpace ℝ (Fin N) :=
  (WithLp.equiv 2 (Fin N → ℝ)).symm x

/-- `z ∈ ℤ^N` lies in `Λ⊥(A)` iff `A z ≡ 0 (mod q)`, where `A` is the `k×N` matrix with
columns `a_i = A i`; coordinate `r` of `A z` is `∑_i (a_i)_r z_i`.  This is the q-ary lattice
`{z ∈ ℤ^N : A z = 0}` (it contains `qℤ^N` and lies in `ℤ^N`, hence has full rank `N`). -/
def inOrthLattice {N k q : ℕ} (A : Fin N → Fin k → ZMod q) (z : Fin N → ℤ) : Prop :=
  ∀ r : Fin k, (∑ i : Fin N, (z i : ZMod q) * A i r) = 0

/-- `Λ⊥(A)` as a subset of `EuclideanSpace ℝ (Fin N)` (full-rank real lattice). -/
def orthLatticeReal {N k q : ℕ} (A : Fin N → Fin k → ZMod q) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  { x | ∃ z : Fin N → ℤ, inOrthLattice A z ∧ x = toEuclid (fun i => (z i : ℝ)) }

/-- The last successive minimum `λ_N(L)` of a rank-`N` lattice `L`: the least `r` such that
`L` contains `N` linearly independent vectors of Euclidean norm `≤ r`.  For a full-rank
lattice the defining set is nonempty (N independent lattice vectors always exist) and bounded
below by `0`, so `sInf` is the genuine positive value. -/
noncomputable def lambdaN (N : ℕ) (L : Set (EuclideanSpace ℝ (Fin N))) : ℝ :=
  sInf { r : ℝ | ∃ v : Fin N → EuclideanSpace ℝ (Fin N),
          (∀ i, v i ∈ L) ∧ LinearIndependent ℝ v ∧ ∀ i, ‖v i‖ ≤ r }

/-- `z = (z_1,…,z_N)` is a solution of `SIVP_γ` for `Λ⊥(A)`: `N` linearly independent lattice
vectors, each of Euclidean norm at most `γ · λ_N(Λ⊥(A))`.  (Def. 1.3 / 1.4: SIVP_γ asks for
`n = rk L` linearly independent vectors of `L` of norm `≤ γ λ_n(L)`; here `n = N`.) -/
def IsSIVPSolution {N k q : ℕ} (γ : ℝ) (A : Fin N → Fin k → ZMod q)
    (z : Fin N → Fin N → ℤ) : Prop :=
  (∀ i, inOrthLattice A (z i)) ∧
  LinearIndependent ℝ (fun i => toEuclid (fun j => (z i j : ℝ))) ∧
  (∀ i, ‖toEuclid (fun j => (z i j : ℝ))‖ ≤ γ * lambdaN N (orthLatticeReal A))

/-! ## The LWE instance

`LWE_{k,m,q,ς}` (Def. 3.1): `m` independent samples `(a_i, b_i) ∈ ℤ_q^k × ℝ/ℤ`, with `a_i`
uniform, `b_i = ⟨a_i, s⟩/q + e_i mod 1`, `e_i ∼ ν_ς` (continuous Gaussian of width `ς`)
independent of `a_i`, then `b_i` truncated to finitely many binary digits.  Here `m = N` and
`ς = α`.  The continuous Gaussian `ν_α` of width `α` has density `α^{-1}exp(−πx²/α²)`, i.e.
mean `0` and variance `α²/(2π)`. -/

/-- Variance of the width-`α` continuous Gaussian `ν_α`. -/
noncomputable def gaussVar (α : ℝ) : ℝ≥0 := Real.toNNReal (α ^ 2 / (2 * Real.pi))

/-- The untruncated right-hand side `⟨a_i,s⟩/q + e_i mod 1 ∈ [0,1)`, where `a_i = a i`. -/
noncomputable def bUntrunc {N k q : ℕ} (s : Fin k → ZMod q) (a : Fin N → Fin k → ZMod q)
    (e : Fin N → ℝ) (i : Fin N) : ℝ :=
  Int.fract (((∑ j, a i j * s j).val : ℝ) / (q : ℝ) + e i)

/-- Truncation of `b_i` to `bden i` binary digits, stored as the integer numerator
`⌊b_i · 2^(bden i)⌋`; the dyadic value is `bnum i / 2^(bden i)`. -/
noncomputable def bNumer {N k q : ℕ} (s : Fin k → ZMod q) (a : Fin N → Fin k → ZMod q)
    (e : Fin N → ℝ) (bden : Fin N → ℕ) (i : Fin N) : ℤ :=
  ⌊bUntrunc s a e i * (2 : ℝ) ^ (bden i)⌋

/-! ## Theorem C -/

/--
Theorem C (reading).  `∃` an absolute constant `C` and `∃` one program `prog` (the classical
polynomial-time algorithm, a single finite object serving every input) such that for all
admissible parameters, every secret `s`, and every joint law of the instance and the SIVP
solution with the stated independence structure, the algorithm fails to output `s` with
probability at most `ε + 2^{−N/8}`.
-/
theorem reading_thm_C :
    ∃ (C : ℝ) (prog : List Bool), PolyTime prog ∧
      ∀ (N k q : ℕ) [NeZero q] (α γ ε : ℝ) (d : Fin N → ℕ)
        -- parameter hypotheses, exactly as printed
        (_hN : C ≤ (N : ℝ))
        (_hk1 : 1 ≤ k) (_hk2 : 4 * k ≤ 3 * N) (_hq : 2 ≤ q)
        (_hqN : C * Real.sqrt N ≤ (q : ℝ) ^ ((k : ℝ) / N))
        (_hlogq : Real.logb 2 q ≤ (2 : ℝ) ^ N)
        (_hα : 0 < α) (_hγ : 1 ≤ γ) (_hε0 : 0 < ε) (_hε1 : ε < 1)
        (_hmain : C * γ * Real.sqrt ((N : ℝ) * Real.log ((N : ℝ) / ε))
                    * (q : ℝ) ^ ((k : ℝ) / N) ≤ 1 / α)
        -- b_i truncated to at least log(CN/α) binary digits (log = log₂)
        (_hdigits : ∀ i, Real.logb 2 (C * N / α) ≤ (d i : ℝ))
        -- an arbitrary secret
        (s : Fin k → ZMod q)
        -- the probability space carrying the instance and the SIVP solution
        (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (aRV : Ω → (Fin N → Fin k → ZMod q)) (haRV : Measurable aRV)
        (eRV : Ω → (Fin N → ℝ)) (_heRV : Measurable eRV)
        (zRV : Ω → (Fin N → Fin N → ℤ)) (_hzRV : Measurable zRV)
        -- the a_i are uniform and independent (joint law = uniform on the product)
        (_hAlaw : Measure.map aRV μ
                    = (PMF.uniformOfFintype (Fin N → Fin k → ZMod q)).toMeasure)
        -- the errors e_i are i.i.d. ν_α
        (_hElaw : Measure.map eRV μ
                    = Measure.pi (fun _ : Fin N => gaussianReal 0 (gaussVar α)))
        -- the errors are independent of A
        (_hIndep : IndepFun aRV eRV μ)
        -- (z_1,…,z_N) is conditionally independent of the errors given A
        (_hCondIndep : zRV ⟂ᵢ[aRV, haRV; μ] eRV)
        -- almost surely, (z_1,…,z_N) is a genuine SIVP_γ solution for Λ⊥(A)
        (_hSIVP : ∀ᵐ ω ∂μ, IsSIVPSolution γ (aRV ω) (zRV ω)),
        -- conclusion: failure probability ≤ ε + 2^{−N/8}
        μ { ω | (exec prog (encodeInput
              { N := N, k := k, q := q, A := aRV ω,
                bnum := fun i => bNumer s (aRV ω) (eRV ω) d i,
                bden := d, z := zRV ω })).1 ≠ encodeSecret k q s }
          ≤ ENNReal.ofReal (ε + (2 : ℝ) ^ (-(N : ℝ) / 8)) := by
  sorry

end ReaderLat3D

/-
================================================================================
COMMENTARY: ambiguities, choices, model hygiene, junk values
================================================================================

QUANTIFIER ORDER (brief: what C may depend on; one algorithm for all inputs).
  The statement is `∃ C, ∃ prog, PolyTime prog ∧ ∀ (everything else), …`.  So C and prog are
  ABSOLUTE: one constant and one program (`prog : List Bool`, a finite object) serve every
  N,k,q,α,γ,ε, every secret s, and every joint law of (instance, z).  This matches "There are
  an absolute constant C and a classical polynomial-time algorithm with the following
  property."  The algorithm is fixed strictly before the input (it is `prog`, chosen under the
  outer `∃`, before the universally-quantified input `ω`), so it cannot be an arbitrary
  function of the input.

ALGORITHM MODEL / TIME (brief: finite object; time measured how, polynomial in what).
  - Finite object: `prog : List Bool`.
  - Semantics: one fixed opaque evaluator `exec : List Bool → List Bool → List Bool × ℕ`,
    `exec prog input = (output, steps)`.  Opaque and fixed before everything, so it is a
    genuine deterministic machine, not a slot the proof can fill per-input.
  - Time: `(exec prog input).2`, the step count.  `PolyTime prog` bounds it by
    `a·(|input|+1)^b + a` — polynomial in the BIT LENGTH `input.length` of the input, uniformly
    over inputs (the paper's convention §1.1–1.2: time polynomial in the bit length of the
    input; here the only input is the instance together with z, so "polynomial time" = polynomial
    in that bit length).  The `+1` avoids `0^0`/`log 0` style degeneracies for the empty input.
  - A honest object satisfying `PolyTime`: the actual reduction of the paper (Babai rounding
    w.r.t. the dual basis of z_1,…,z_N plus Pei09/GPV08 inversion), compiled to a program; its
    step count is polynomial in the input bit length.

INPUT ENCODING (brief: self-delimiting where inputs are concatenated).
  The input is `encodeInput (data : InputData)`, one bit string.  `InputData` bundles the
  dimensions, the matrix A (columns a_i), the dyadic truncated b_i = bnum i / 2^(bden i)
  (numerator + digit count, a finite object), and z.  `encodeInput` is assumed injective
  (`encodeInput_injective`) — the self-delimiting property: concatenated pieces are uniquely
  recoverable, so two different instances never map to the same bit string and the algorithm
  is never forced to confuse distinct inputs (prevents a spuriously-too-weak model).  Dually,
  the output is read by the fixed injective `encodeSecret`; "output = encodeSecret k q s" means
  the algorithm outputs exactly s.  Neither axiom appears in the theorem statement; they only
  document that the fixed model is self-delimiting (both are satisfiable — real binary encodings
  are injective).

Λ⊥(A) and SIVP_γ (brief: the q-ary lattice; what a solution is).
  - `inOrthLattice A z` : `∀ r, ∑_i z_i (a_i)_r = 0 in ZMod q`, i.e. A z ≡ 0 (mod q), where A
    is the k×N matrix with columns a_i.  This is {z ∈ ℤ^N : A z = 0}; it contains qℤ^N and lies
    in ℤ^N, hence is a full-rank (rank N) q-ary lattice.
  - `lambdaN N L` : the last successive minimum λ_N(L) = least r admitting N linearly
    independent lattice vectors of Euclidean norm ≤ r.  Euclidean norm is forced by embedding
    into `EuclideanSpace ℝ (Fin N)` via `toEuclid`; a plain `Fin N → ℝ` would give the WRONG
    (sup) norm.
  - `IsSIVPSolution γ A z` : N linearly independent vectors z_i ∈ Λ⊥(A) with
    ‖z_i‖ ≤ γ·λ_N(Λ⊥(A)).  This is "a solution of SIVP_γ for Λ⊥(A)" (Def 1.3/1.4, n = N).
  - Honest object satisfying `_hSIVP`: for q-ary Λ⊥(A) of full rank N, an LLL/Siegel-reduced
    basis scaled to the γ-bound gives N independent short vectors (a deterministic function of
    A), which is trivially conditionally independent of the errors given A.

LWE INSTANCE, ARBITRARY SECRET, ERROR LAW (brief).
  - Secret s : Fin k → ZMod q is a plain universally-quantified parameter — "arbitrary secret"
    (worst case over s), NOT drawn from any distribution.
  - a_i uniform & independent: `Measure.map aRV μ = uniform on (Fin N → Fin k → ZMod q)`;
    uniform on the product is the joint law of i.i.d. uniform a_i.
  - e_i ∼ ν_α i.i.d.: `Measure.map eRV μ = Measure.pi (fun _ => gaussianReal 0 (gaussVar α))`,
    `gaussVar α = α²/(2π)` the variance of the width-α continuous Gaussian ν_α (Def 3.1 /
    §1.3: density α^{-1}exp(−πx²/α²), std dev α/√(2π)).
  - errors independent of A: `IndepFun aRV eRV μ`.
  - b_i = ⟨a_i,s⟩/q + e_i mod 1 : `bUntrunc`, with ⟨a_i,s⟩ = ∑_j (a_i)_j s_j in ZMod q, value
    `(·).val`, /q, + e_i, then `Int.fract` for "mod 1" into [0,1).
  - Honest instance: pick s = 0, a_i uniform, e_i ∼ ν_α independent, d i = ⌈log(CN/α)⌉.

TRUNCATION (brief: to binary digits).
  `bNumer … d i = ⌊b_i · 2^(d i)⌋`, the b_i truncated to `d i` binary digits (value
  bNumer/2^(d i)).  Hypothesis `_hdigits`: `d i ≥ log₂(CN/α)` for each i — "truncated to at
  least log(CN/α) binary digits" (log = log₂, §1.1).  Choice: per-coordinate digit counts d_i
  (faithful to "the numbers b_i are truncated to at least …"); a single common d ≥ bound is the
  special case d_i ≡ d and is also admissible.

"GIVEN THE INSTANCE AND z" / INPUT RECEIVED (brief).
  The algorithm receives exactly `encodeInput {A, truncated b, z, dims}` — the instance
  (dimensions, a_i, truncated b_i) and z_1,…,z_N — and NOTHING else: not s, not the errors e_i,
  not α/γ/ε.  This is the literal "Given the instance and z_1,…,z_N".  The truncation precision
  d_i is part of the instance (field `bden`).

PROBABILITY (brief: over what space, what joint law, conditional independence).
  - Space: an abstract probability space (Ω, μ), `IsProbabilityMeasure μ`.
  - Joint law: a_i uniform i.i.d. (_hAlaw), e_i i.i.d. ν_α (_hElaw), (A,e) independent
    (_hIndep), b_i a deterministic function of (a_i, s, e_i) via bNumer, z a random variable
    that is almost surely a valid SIVP_γ solution for Λ⊥(A) (_hSIVP).
  - "conditionally independent of the errors given A": `zRV ⟂ᵢ[aRV, haRV; μ] eRV`
    (`ProbabilityTheory.CondIndepFun` given the σ-algebra generated by aRV): the SIVP solution
    carries no information about the errors beyond what A already determines.  This is the key
    hypothesis the paper insists on.
  - "except with probability ε + 2^{−N/8} over the instance and z": stated as the failure
    event {ω | output ≠ encodeSecret k q s} having μ-measure ≤ ENNReal.ofReal(ε + 2^{−N/8}).
    Using the FAILURE event with an UPPER bound (outer measure) is the safe faithful reading of
    "except with probability p" and needs no measurability assumption on the event.

JUNK VALUES.
  - `sInf ∅ = 0` in `lambdaN`: the defining set is nonempty for the full-rank lattice Λ⊥(A), so
    λ_N is the genuine positive value.  Even if it degenerated to 0, it occurs only in the
    HYPOTHESIS bound ‖z_i‖ ≤ γ·λ_N, making `_hSIVP` HARDER to satisfy (not easier) — it cannot
    weaken the conclusion.
  - Division by q in `bUntrunc`: q ≥ 2, never 0.
  - `(·).val`, `Int.fract`: total, land in ℕ resp. [0,1); no junk.
  - `Real.sqrt` of `N·ln(N/ε)` and `N`: arguments ≥ 0 (N ≥ C large, N/ε > 1 since ε<1 so
    ln > 0); `Real.logb 2 q` with q ≥ 2 and `Real.logb 2 (CN/α)` with CN/α > 0 are well-posed;
    `(q:ℝ)^((k:ℝ)/N)` and `(2:ℝ)^(−N/8)` are `rpow` at positive bases — no junk.  A degenerate
    regime (ε near 1, or the term exceeding 1) only makes the bound vacuous, matching the paper.
  - `ENNReal.ofReal` clamps a negative argument to 0; here ε + 2^{−N/8} > 0, so it is faithful.

MODEL-HYGIENE SUMMARY.
  Each hypothesis is satisfiable by an honest object (noted above); the algorithm is a finite
  object fixed before the input with time polynomial in the input bit length; the encoding is
  injective/self-delimiting; the output convention is injective; the conclusion bounds the
  failure probability, not an outer measure of success, so the model is neither spuriously too
  weak (which would make the claim false) nor stronger than printed.

REMAINING UNCERTAINTY.
  `[NeZero q]` is added as an instance so that `ZMod q` is a Fintype (needed for the uniform
  law); it is implied by q ≥ 2 and adds no strength.  `[StandardBorelSpace Ω]` is a mild
  technical assumption needed for Mathlib's conditional-independence predicate (it builds a
  regular conditional kernel); every honest sample space here (finite sets × ℝ^N × ℤ-lattices)
  is standard Borel, so it costs no generality.  `exec`, `encodeInput`, `encodeSecret` are
  opaque (a fixed but unspecified standard model); the reading commits to the SHAPE of the
  statement, which is what faithfulness concerns.
-/
