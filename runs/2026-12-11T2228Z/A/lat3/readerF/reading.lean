import Mathlib

/-!
# Reader F: Theorem C of "A converse of the dual attack, and a quantum equivalence of SIVP and
LWE at small noise rates" (Anthropic, November 2026), paper page 54 (excerpt page 20).

Printed statement (read from the PDF):

  Theorem C (Reduction from search LWE to approximate SIVP). There are an absolute constant C and a
  classical polynomial-time algorithm with the following property. Let N ≥ C, 1 ≤ k ≤ (3/4)N and
  q ≥ 2 be integers with q^{k/N} ≥ C√N and log q ≤ 2^N, let α > 0, γ ≥ 1 and ε ∈ (0,1), and
  suppose that
        1/α ≥ C γ √(N ln(N/ε)) q^{k/N}.
  Let (a_i, b_i)_{i≤N} be an instance of LWE_{k,N,q,α} with an arbitrary secret, in which the
  numbers b_i are truncated to at least log(CN/α) binary digits, and let A ∈ Z_q^{k×N} be the
  matrix with columns a_1, …, a_N. Let z_1, …, z_N be a solution of SIVP_γ for the q-ary lattice
  Λ⊥(A) = {z ∈ Z^N : Az = 0}, and suppose that (z_1, …, z_N) is conditionally independent of the
  errors of the instance given A. Given the instance and z_1, …, z_N, the algorithm finds the
  secret, except with probability ε + 2^{−N/8} over the instance and z_1, …, z_N.

Conventions used (Preliminaries, paper page 12 = excerpt page 5, §1.1):
* "We write log = log₂ and ln = log_e."  → `Real.logb 2`, `Real.log`.
* "The letter C denotes a positive constant, which may be different at each occurrence, except
  within a statement that asserts the existence of such a constant C"  → Theorem C asserts the
  existence of C, so ONE constant `C > 0` is used at all five occurrences.
* "The bit length of a rational number, vector, or matrix, or of a list of these, is the number of
  bits of its binary encoding."  → time is measured against the length of a binary,
  self-delimiting encoding of the input (`inputWord`), whose length is within a constant factor
  (plus the number of items) of the paper's bit length; this does not change "polynomial".
* "‖·‖ is the Euclidean norm of a vector" → `eucNorm` (NOT Mathlib's sup norm on `Fin N → ℝ`).
* "An assertion holds except with probability p if it holds with probability at least 1 − p."
* Polynomial time (e.g. Thm 4.7, p. 23: "it runs in time polynomial in the bit length of its
  input"; Lemma 1.8, p. 15: "halt on every run within a number of steps polynomial in the bit
  length of their input") → time polynomial in the bit length of the input, on every run.
* §1.4 (p. 15): "The algorithms of our theorems use uniform random bits." → the algorithm may be
  randomized; its coins are uniform and independent of everything else.

Definitions (paper p. 14 = excerpt p. 7; p. 19 = excerpt p. 12):
* Λ⊥(A) = {z ∈ Z^m : Az = 0} (Def. 1.3 and after; Theorem C restates it with m = N).
* SIVP_γ "asks for n linearly independent vectors of L of norm at most γ λ_n(L)" (§1.2), here
  n = N = rank Λ⊥(A) (Λ⊥(A) ⊇ qZ^N has full rank N).
* Def. 3.1(a): an instance of LWE_{k,m,q,ς} with secret s ∈ Z_q^k consists of m independent samples
  (a_i, b_i) ∈ Z_q^k × R/Z, a_i uniform, b_i = ⟨a_i, s⟩/q + e_i mod 1, e_i ∼ ν_ς independent of
  a_i; "The numbers b_i ∈ [0,1) are truncated to a fixed number of binary digits".
* §1.3 (p. 14–15): "The continuous Gaussian ν_s of width s on a Euclidean space of dimension r has
  density s^{−r} ρ_s", ρ_s(x) = exp(−π‖x‖²/s²). Here r = 1, s = α.
-/

namespace ReaderLat3F

open MeasureTheory Turing

/-! ## Lattices and SIVP -/

/-- Euclidean norm of an integer vector (paper §1.1: ‖·‖ is the Euclidean norm). -/
noncomputable def eucNorm {N : ℕ} (v : Fin N → ℤ) : ℝ :=
  Real.sqrt (∑ i, ((v i : ℝ)) ^ 2)

/-- The q-ary lattice Λ⊥(A) = {z ∈ Z^N : Az = 0 in Z_q^k}, A ∈ Z_q^{k×N}. -/
def qaryLattice {q k N : ℕ} (A : Matrix (Fin k) (Fin N) (ZMod q)) : Set (Fin N → ℤ) :=
  {z | A.mulVec (fun j => (z j : ZMod q)) = 0}

/-- A family of N integer vectors, viewed in ℝ^N, is linearly independent (over ℝ). -/
def IntVecsLinIndep {N : ℕ} (v : Fin N → Fin N → ℤ) : Prop :=
  LinearIndependent ℝ (fun j : Fin N => fun i : Fin N => (v j i : ℝ))

/-- The N-th successive minimum λ_N(Λ⊥(A)): the least r such that Λ⊥(A) contains N linearly
independent vectors of norm at most r.
Junk check: the set is nonempty (the vectors q·e_j lie in Λ⊥(A) and are linearly independent,
q ≥ 2) and bounded below by 0 when N ≥ 1 (each r in it is ≥ the norm of a vector); under the
hypotheses N ≥ 2, so `sInf` is the true infimum (and is attained, the lattice being discrete). -/
noncomputable def lambdaN {q k N : ℕ} (A : Matrix (Fin k) (Fin N) (ZMod q)) : ℝ :=
  sInf {r : ℝ | ∃ v : Fin N → Fin N → ℤ,
    (∀ j, v j ∈ qaryLattice A) ∧ IntVecsLinIndep v ∧ ∀ j, eucNorm (v j) ≤ r}

/-- (z_1, …, z_N) is a solution of SIVP_γ for Λ⊥(A): N linearly independent vectors of Λ⊥(A),
each of norm at most γ λ_N(Λ⊥(A)) (paper §1.2). -/
def IsSIVPSolution {q k N : ℕ} (γ : ℝ) (A : Matrix (Fin k) (Fin N) (ZMod q))
    (z : Fin N → Fin N → ℤ) : Prop :=
  (∀ j, z j ∈ qaryLattice A) ∧ IntVecsLinIndep z ∧ ∀ j, eucNorm (z j) ≤ γ * lambdaN A

/-! ## LWE with continuous Gaussian errors and truncated b_i -/

/-- ν_α on ℝ: density α^{-1} ρ_α(x) = α^{-1} exp(−π x²/α²) w.r.t. Lebesgue measure (§1.3, r = 1).
For α > 0 this is a probability measure (it is `gaussianReal 0 (α²/(2π))`). -/
noncomputable def contGauss (α : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (α⁻¹ * Real.exp (-Real.pi * x ^ 2 / α ^ 2)))

/-- ⟨a_i, s⟩ ∈ Z_q for the column a_i of A. -/
def innerCol {q k N : ℕ} (A : Matrix (Fin k) (Fin N) (ZMod q)) (s : Fin k → ZMod q) (i : Fin N) :
    ZMod q :=
  ∑ j, A j i * s j

/-- b_i = ⟨a_i, s⟩/q + e_i mod 1, as the representative in [0,1). The representative of ⟨a_i,s⟩
in [0,q) is used; any representative gives the same value mod 1. q ≥ 2 so no division by 0. -/
noncomputable def bVal {q k N : ℕ} (A : Matrix (Fin k) (Fin N) (ZMod q)) (s : Fin k → ZMod q)
    (e : Fin N → ℝ) (i : Fin N) : ℝ :=
  Int.fract (((innerCol A s i).val : ℝ) / q + e i)

/-- Truncation of b ∈ [0,1) to its first t binary digits 0.d₁d₂…d_t (most significant first):
d = ⌊2^t b⌋ ∈ [0, 2^t), and digit j+1 is bit (t-1-j) of d. (ℕ subtraction: j < t, so t-1-j is
the true value.) -/
noncomputable def truncDigits (t : ℕ) (b : ℝ) : List Bool :=
  List.ofFn (fun j : Fin t => Nat.testBit (⌊(2 : ℝ) ^ t * b⌋₊) (t - 1 - (j : ℕ)))

/-! ## Self-delimiting binary encoding of the input and of the output -/

/-- Self-delimiting encoding of a bit string: each bit b becomes `true, b`; the end is `false`. -/
def encBits (l : List Bool) : List Bool :=
  l.flatMap (fun b => [true, b]) ++ [false]

/-- Self-delimiting binary encoding of a natural number (binary digits via `Nat.bits`). -/
def encNat (n : ℕ) : List Bool := encBits (Nat.bits n)

/-- Self-delimiting encoding of an integer: sign bit, then |z|. -/
def encInt (z : ℤ) : List Bool := decide (z < 0) :: encNat z.natAbs

/-- The input given to the algorithm: the modulus q and dimensions k, N (parameters of the
problem LWE_{k,N,q,α} of which this is an instance), then for i = 1..N the sample (a_i, b_i)
(the k entries of a_i ∈ Z_q^k as residues in [0,q), then the t truncated binary digits of b_i),
then z_1, …, z_N (N integer entries each). Every field is self-delimiting and the counts are given
by the header, so the concatenation is uniquely decodable. -/
def inputWord {q k N : ℕ} (A : Matrix (Fin k) (Fin N) (ZMod q)) (digits : Fin N → List Bool)
    (z : Fin N → Fin N → ℤ) : List Bool :=
  encNat q ++ encNat k ++ encNat N ++
    (List.ofFn fun i : Fin N =>
      (List.ofFn fun j : Fin k => encNat (A j i).val).flatten ++ encBits (digits i)).flatten ++
    (List.ofFn fun j : Fin N => (List.ofFn fun i : Fin N => encInt (z j i)).flatten).flatten

/-- The required output: the secret s ∈ Z_q^k, entries as residues in [0,q), self-delimiting. -/
def encSecret {q k : ℕ} (s : Fin k → ZMod q) : List Bool :=
  (List.ofFn fun j : Fin k => encNat (s j).val).flatten

/-! ## The model of computation: probabilistic multi-stack machines (Mathlib's TM2) -/

/-- A probabilistic multi-stack Turing machine, a finite object: finitely many stacks, each with a
FINITE alphabet (Mathlib's `FinTM2` only requires the input alphabet to be finite; we require all
of them, so that one step cannot act on an unbounded symbol), finitely many labels and internal
states, and a program `m` assigning to each label a finite `TM2.Stmt` (a finite tree of
push/pop/peek/branch/goto/halt instructions whose functions are maps between finite types).
The input bits are written on stack `kIn`, a string of uniform random bits on stack `kRnd`;
the output is read off stack `kOut` when the machine halts. -/
structure Machine where
  K : Type
  [decK : DecidableEq K]
  [finK : Fintype K]
  Γ : K → Type
  [finΓ : ∀ k, Fintype (Γ k)]
  Λ : Type
  [finΛ : Fintype Λ]
  σ : Type
  [finσ : Fintype σ]
  main : Λ
  initState : σ
  m : Λ → TM2.Stmt Γ Λ σ
  kIn : K
  kRnd : K
  kOut : K
  in_ne_rnd : kIn ≠ kRnd
  inSym : Bool → Γ kIn
  rndSym : Bool → Γ kRnd
  outRd : Γ kOut → Bool

attribute [instance] Machine.decK

/-- Configurations of the machine. -/
abbrev Machine.Cfg (M : Machine) : Type := TM2.Cfg M.Γ M.Λ M.σ

/-- Initial configuration on input bits `w` and random bits `r`; all other stacks empty. -/
def Machine.initCfg (M : Machine) (w r : List Bool) : M.Cfg :=
  ⟨some M.main, M.initState,
    Function.update (Function.update (fun _ => []) M.kIn (w.map M.inSym)) M.kRnd
      (r.map M.rndSym)⟩

/-- The configuration after n steps (`none` once the machine has halted and stepped again).
One step = one execution of the statement of the current label (Mathlib's TM2 step); a statement
is a fixed finite tree, so this counts elementary stack operations up to a constant factor. -/
def Machine.run (M : Machine) (n : ℕ) (c : M.Cfg) : Option M.Cfg :=
  (fun o => o.bind (TM2.step M.m))^[n] (some c)

/-- The machine, on input `w` with random bits `r`, halts within T steps. -/
def Machine.HaltsWithin (M : Machine) (w r : List Bool) (T : ℕ) : Prop :=
  ∃ n ≤ T, ∃ c : M.Cfg, M.run n (M.initCfg w r) = some c ∧ c.l = none

/-- The machine, on input `w` with random bits `r`, halts within T steps with output `out`
on stack `kOut`. (A halted configuration is followed by `none`, so the halting configuration
reached is unique.) -/
def Machine.OutputsWithin (M : Machine) (w r : List Bool) (T : ℕ) (out : List Bool) : Prop :=
  ∃ n ≤ T, ∃ c : M.Cfg, M.run n (M.initCfg w r) = some c ∧ c.l = none ∧
    (c.stk M.kOut).map M.outRd = out

/-- Polynomial time: on EVERY input word w (valid encoding or not) and EVERY string of
p(|w|) random bits, the machine halts within p(|w|) steps. Time is measured in the length |w| of
the binary input (the paper's bit length up to a constant factor); the random bits are not
counted in the length. -/
def Machine.PolyTime (M : Machine) (p : Polynomial ℕ) : Prop :=
  ∀ w r : List Bool, r.length = p.eval w.length → M.HaltsWithin w r (p.eval w.length)

open Classical in
/-- Probability over the uniform random string r ∈ {0,1}^{p(|w|)} that the machine does NOT
output `out` within p(|w|) steps. (2^L ≠ 0, ⊤ in ℝ≥0∞, so no junk division.) -/
noncomputable def Machine.failFrac (M : Machine) (p : Polynomial ℕ) (w out : List Bool) :
    ENNReal :=
  ((Finset.univ.filter (fun r : Fin (p.eval w.length) → Bool =>
      ¬ M.OutputsWithin w (List.ofFn r) (p.eval w.length) out)).card : ENNReal) /
    (2 : ENNReal) ^ (p.eval w.length)

/-! ## The claim -/

/-- Theorem C, read literally.

Quantifier order: ∃ C > 0 (absolute), ∃ machine M and polynomial p (fixed before any input,
depending on nothing), M runs in time p, and for ALL parameters N, k, q, α, γ, ε, truncation
length t, secret s, and ALL probability spaces carrying (A, e, Z) with the required joint law,
the failure probability (over A, e, Z and the coins of M) is ≤ ε + 2^{-N/8}.

Which honest object satisfies each hypothesis (non-vacuity):
* `hC`, `hN`, `hk1`, `hk2`, `hq`, `hqk`, `hlogq`: for any C > 0 take k = 1, N ≥ max(C, 2) and
  q = 2^ℓ with ℓ ≥ N·log(C√N) (then q^{1/N} ≥ C√N) and ℓ ≤ 2^N.
* `hα`, `hγ`, `hε`, `hαbound`: γ = 1, ε = 1/2, α = 1/(C√(N ln 2N) q^{k/N}) > 0.
* `ht`: t = ⌈log(CN/α)⌉₊ (any larger t also).
* `s`: any secret, e.g. 0.
* Ω, P, A, e, Z: Ω = Matrix × (Fin N → ℝ) with P = uniform ⊗ ν_α^N (so `hlaw` holds), A, e the
  projections (`hAmeas`, `he`), and Z = f(A) where f(A) is a fixed choice of N linearly
  independent vectors of Λ⊥(A) of norms ≤ λ_N(Λ⊥(A)) (it exists: the infimum defining λ_N is
  attained since the lattice is discrete), so `hZmeas` (A is discrete) and `hSIVP` (γ ≥ 1) hold,
  and Z, being a function of A, is conditionally independent of e given A (`hCI`).
-/
theorem reading_thm_C :
    ∃ C : ℝ, 0 < C ∧ ∃ (M : Machine) (p : Polynomial ℕ), M.PolyTime p ∧
      ∀ (N k q : ℕ) (α γ ε : ℝ) (t : ℕ) (s : Fin k → ZMod q),
        (C ≤ (N : ℝ)) → (1 ≤ k) → ((k : ℝ) ≤ 3 / 4 * (N : ℝ)) → (2 ≤ q) →
        (C * Real.sqrt N ≤ (q : ℝ) ^ ((k : ℝ) / N)) →
        (Real.logb 2 q ≤ (2 : ℝ) ^ N) →
        (0 < α) → (1 ≤ γ) → (0 < ε) → (ε < 1) →
        (C * γ * Real.sqrt (N * Real.log (N / ε)) * (q : ℝ) ^ ((k : ℝ) / N) ≤ 1 / α) →
        -- the b_i are truncated to t ≥ log(CN/α) binary digits
        (Real.logb 2 (C * N / α) ≤ (t : ℝ)) →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (A : Ω → Matrix (Fin k) (Fin N) (ZMod q)) (e : Ω → Fin N → ℝ)
          (Z : Ω → Fin N → Fin N → ℤ),
          -- measurability of the random objects (A and Z are discrete)
          (∀ A₀, MeasurableSet {ω | A ω = A₀}) → Measurable e →
          (∀ Z₀, MeasurableSet {ω | Z ω = Z₀}) →
          -- the instance: A uniform on Z_q^{k×N} (i.e. a_1..a_N iid uniform on Z_q^k),
          -- e_1..e_N iid ∼ ν_α, independent of A
          (∀ A₀ (S : Set (Fin N → ℝ)), MeasurableSet S →
            P {ω | A ω = A₀ ∧ e ω ∈ S} =
              ((q : ENNReal) ^ (k * N))⁻¹ * Measure.pi (fun _ : Fin N => contGauss α) S) →
          -- z_1..z_N is (always) a solution of SIVP_γ for Λ⊥(A)
          (∀ ω, IsSIVPSolution γ (A ω) (Z ω)) →
          -- (z_1..z_N) conditionally independent of (e_1..e_N) given A (A, Z discrete)
          (∀ A₀ Z₀ (S : Set (Fin N → ℝ)), MeasurableSet S →
            P {ω | A ω = A₀ ∧ Z ω = Z₀ ∧ e ω ∈ S} * P {ω | A ω = A₀} =
              P {ω | A ω = A₀ ∧ Z ω = Z₀} * P {ω | A ω = A₀ ∧ e ω ∈ S}) →
          -- failure probability over the instance, z_1..z_N and the coins of the algorithm
          (∑' w : List Bool,
              P {ω | inputWord (A ω) (fun i => truncDigits t (bVal (A ω) s (e ω) i)) (Z ω) = w}
                * M.failFrac p w (encSecret s))
            ≤ ENNReal.ofReal (ε + (2 : ℝ) ^ (-(N : ℝ) / 8)) := by
  sorry

end ReaderLat3F

/-!
## Junk values

* `Real.logb 2 q` (log q ≤ 2^N): q ≥ 2, argument > 1. `Real.logb 2 (C*N/α)`: C > 0, N ≥ 2, α > 0,
  argument > 0 (if it is < 1 the bound t ≥ log(...) is a true negative bound, as printed).
* `Real.log (N/ε)`: N ≥ 2 and ε ∈ (0,1), so N/ε > 2, log > 0; `Real.sqrt (N·ln(N/ε))` of a
  positive number; `Real.sqrt N` of N ≥ 2.
* rpow `q^(k/N)`: base q ≥ 2 > 0; N ≥ 2 (from 1 ≤ k ≤ 3N/4) so `k/N` is no division by 0.
  `2^(-N/8)`: base 2 > 0. `1/α`, `α⁻¹`, `/α^2`: α > 0.
* `/ q` in `bVal`: q ≥ 2. `ZMod.val`: q ≥ 2 so val ∈ [0,q) (the ZMod 0 = ℤ case cannot arise).
* `⌊2^t b⌋₊`: b ∈ [0,1) so the argument is ≥ 0; ℕ subtraction `t - 1 - j` with j < t is exact.
* `sInf` in `lambdaN`: nonempty and bounded below (see its docstring); if it were junk 0, SIVP
  would demand norm ≤ 0, an unsatisfiable hypothesis — this cannot happen here.
* ENNReal: `(q^(kN))⁻¹` with q ≥ 2 is finite positive; `/ 2^L` with 2^L ∉ {0, ⊤}.
* `P {…}` of a set that might fail to be measurable is the outer measure, which is ≥ the honest
  value, so using it in the failure sum can only make the claim harder (all these sets are in fact
  measurable: the word is a measurable function of the measurable A, e, Z with countable range).
  The failure probability is written as a countable sum over input words exactly so that no
  lower-integral of a possibly non-measurable function enters.
* `contGauss α` is a probability measure for α > 0 (∫ exp(−πx²/α²) dx = α); no junk.

## Ambiguities and choices

1. Machine model. "Classical polynomial-time algorithm" is not defined in the excerpt beyond the
   conventions quoted above. Chosen: Mathlib's TM2 (multi-stack) machine with all alphabets,
   states, labels and stacks finite (strengthening `FinTM2`, which leaves the work-stack
   alphabets unrestricted), plus a stack of uniform random bits (§1.4: algorithms use uniform
   random bits). Polynomially equivalent to Turing machines. Randomness is allowed because the
   paper's algorithms are probabilistic by convention; a deterministic algorithm (Babai rounding)
   is a special case, so this does not weaken the printed claim beyond its intended meaning.
2. Random bits: exactly p(|w|) of them, equal to the time bound; the machine may pop several per
   step, so it could exhaust them — harmless since p is existentially chosen (enlarge p).
3. Time: polynomial in the bit length of the whole input (instance and z_1..z_N), required on
   every input word and every coin string (not only on honest inputs); any polynomial-time
   algorithm can be clocked, so this is not stronger than intended.
4. Input: besides the instance (a_i, b_i) and z_1..z_N, the algorithm is given q, k and N (the
   parameters of LWE_{k,N,q,α}, needed to interpret Z_q); it is NOT given α, γ, ε, C or s.
   t is visible as the length of each digit string. Encoding: self-delimiting binary as above.
5. Truncation: "truncated" read as rounding down b_i ∈ [0,1) to t binary digits (⌊2^t b_i⌋/2^t),
   with t a fixed natural number ≥ log(CN/α) chosen arbitrarily (universally quantified); the
   algorithm sees only the truncated digits.
6. "Arbitrary secret": s is fixed (universally quantified) before the probability space; the law
   of Z may depend on s. The probability is over A, e, Z (arbitrary joint law subject to the
   hypotheses) and the coins.
7. Joint law of the instance: a_1..a_N iid uniform and e_1..e_N iid ν_α, all independent (the N
   samples are independent and e_i is independent of a_i, Def. 3.1(a)); stated on rectangles
   {A = A₀} × S, which determine the law.
8. "Conditionally independent of the errors given A": since A takes finitely many values and Z
   countably many, stated elementarily: P(A=A₀, Z=Z₀, e∈S)·P(A=A₀) = P(A=A₀, Z=Z₀)·P(A=A₀, e∈S).
   Independence is from the error vector (e_1..e_N) jointly. Z may also use extra randomness
   (Ω is arbitrary).
9. "Let z_1..z_N be a solution": required for every outcome ω (rather than almost surely); the
   two readings are equivalent for the probability bound, since a null-set modification preserves
   the law hypotheses and SIVP solutions always exist.
10. SIVP_γ for Λ⊥(A): rank N lattice, N linearly independent (over ℝ) vectors of Euclidean norm
   ≤ γ λ_N; λ_N defined as the least max-norm of N linearly independent lattice vectors (equal to
   the usual successive minimum). The SIVP instance is "the lattice", no basis is part of the
   algorithm's input (none is printed).
11. Single constant C > 0 for all occurrences (convention p. 12); all hypotheses are monotone in C,
   so a single C is the natural reading.
12. "Finds the secret": the halting output equals the encoding of s ∈ Z_q^k (residues in [0,q)),
   within the time bound.
13. "except with probability ε + 2^{−N/8}": failure probability ≤ ε + 2^{−N/8} (p. 12 convention).
14. α > 0 (as printed; Def. 3.1 only needs ς > 0); α < 1 follows from the hypotheses anyway.
-/
