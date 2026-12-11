import Mathlib

/-!
# Blind reading (reader A) of "Public-key encryption from GapSVP within Õ(n), classically"
(Anthropic, November 2026), paper `lattices/4`.

Claims stated: Theorem 1.2, Theorem 1.3, Corollary 1.4 (a), (b), Corollary 8.3.
Every formula was read from `sources/excerpt.pdf` (pages 2, 3, 36, 37, 40 of the excerpt).
All definitions are complete; `sorry` appears only in the five claim theorems.
The comment block at the end of the file lists every ambiguity and the choice made.
-/

noncomputable section

namespace ReaderLat4A

open Finset

/-! ## 1. Bit strings: the input encoding (Appendix A: integers in binary, rationals as
fractions, α given by the rational α²; the bit length of the input is its number of bits) -/

/-- Self-delimiting encoding of a bit string: each bit `b` becomes `[true, b]`, and the string
ends with `[false, false]`.  Length `2·|l| + 2`, so it is within a constant factor of the
paper's bit length and is prefix-free (concatenations can be parsed uniquely). -/
def selfDelim (l : List Bool) : List Bool :=
  (l.flatMap fun b => [true, b]) ++ [false, false]

/-- A natural number in binary (`Nat.bits`, least significant bit first), self-delimited. -/
def encNat (a : ℕ) : List Bool := selfDelim (Nat.bits a)

/-- An integer: sign bit, then the binary digits of its absolute value, self-delimited. -/
def encInt (z : ℤ) : List Bool := selfDelim (decide (z < 0) :: Nat.bits z.natAbs)

/-- A rational number as a fraction: numerator (an integer), then denominator (a positive
natural number); Mathlib's `ℚ` is always in lowest terms. -/
def encRat (r : ℚ) : List Bool := encInt r.num ++ encNat r.den

/-- A rational vector, entry by entry. -/
def encVec {n : ℕ} (v : Fin n → ℚ) : List Bool := (List.ofFn fun i => encRat (v i)).flatten

/-- A basis (row `i` is the basis vector `b_i ∈ ℚⁿ`), row by row. -/
def encBasis {r n : ℕ} (B : Fin r → Fin n → ℚ) : List Bool :=
  (List.ofFn fun i => encVec (B i)).flatten

/-! ## 2. Lattices, `λ₁`, `nd`, `ndmin` (Definition 1.1(a),(b)) -/

/-- The lattice vector `∑ᵢ zᵢ bᵢ` for integer coefficients `z`. -/
def latVec {r n : ℕ} (B : Fin r → Fin n → ℚ) (z : Fin r → ℤ) : Fin n → ℚ :=
  fun j => ∑ i, (z i : ℚ) * B i j

/-- Euclidean norm of a rational vector, as a real number. -/
def eucNorm {n : ℕ} (v : Fin n → ℚ) : ℝ := Real.sqrt (∑ j, ((v j : ℚ) : ℝ) ^ 2)

/-- `λ₁(L)`: the least Euclidean norm of a nonzero vector of the lattice `L` spanned by the
rows of `B` (an infimum; it is attained since `L` is discrete). -/
def lambda1 {n : ℕ} (B : Fin n → Fin n → ℚ) : ℝ :=
  sInf {x : ℝ | ∃ z : Fin n → ℤ, latVec B z ≠ 0 ∧ x = eucNorm (latVec B z)}

/-- Gram determinant `det (u uᵀ)` of a family of rational vectors. -/
def gramDet {r n : ℕ} (u : Fin r → Fin n → ℚ) : ℚ :=
  (Matrix.of fun i j => ∑ l, u i l * u j l).det

/-- `nd(U) = det(U)^{1/rk U}`, where `U` is the lattice with basis `u` (rank `r`) and
`det(U) = √(det Gram)` is the volume of `(span U)/U`. -/
def nd {r n : ℕ} (u : Fin r → Fin n → ℚ) : ℝ :=
  (Real.sqrt ((gramDet u : ℚ) : ℝ)) ^ ((1 : ℝ) / (r : ℝ))

/-- `ndmin(L)`: the minimum of `nd(U)` over the sublattices `U ≠ 0` of `L`, of all ranks.
A sublattice `U ≠ 0` of rank `r` is described by a basis: `r ≥ 1` linearly independent
vectors of `L`, given by their integer coefficient vectors `Z j` with respect to `B`
(every nonzero subgroup of `L` is free with such a basis, and `nd` does not depend on the
basis, so this ranges over exactly the sublattices `U ≠ 0`). -/
def ndmin {n : ℕ} (B : Fin n → Fin n → ℚ) : ℝ :=
  sInf {x : ℝ | ∃ (r : ℕ) (Z : Fin r → Fin n → ℤ), 1 ≤ r ∧
      LinearIndependent ℚ (fun j => latVec B (Z j)) ∧ x = nd (fun j => latVec B (Z j))}

/-! ## 3. The machine: probabilistic oracle Turing machine (Section 1.4, Appendix A) -/

/-- Tape symbols: `none` is the blank, `some b` is the bit `b`. -/
abbrev Sym := Option Bool

/-- Head movements: one cell left (stays at cell 0), none, one cell right. -/
inductive Move
  | left
  | stay
  | right

/-- Apply a head movement (`h - 1` is truncated subtraction: at cell `0` the head stays). -/
def Move.apply : Move → ℕ → ℕ
  | .left, h => h - 1
  | .stay, h => h
  | .right, h => h + 1

/-- What a state does.  `compute`: an ordinary step (read the three heads, write, move).
`flip`: read the next bit of the tape of independent uniform random bits (one-way, read-only).
`query`: call the oracle on the content of the query tape (one step).
`accept` / `reject`: halting states (the output). -/
inductive Kind
  | compute
  | flip
  | query
  | accept
  | reject

/-- A probabilistic oracle Turing machine with a finite set of states, a read-only two-way
input tape, one read-write work tape, a read-write query tape, and a one-way tape of
independent uniform random bits. -/
structure POTM where
  /-- the finite set of control states -/
  Q : Type
  [fintypeQ : Fintype Q]
  /-- the start state -/
  start : Q
  /-- the kind of each state -/
  kind : Q → Kind
  /-- transition of a `compute` state: given the symbols under the input, work and query
  heads, the new state, the symbols written on the work and query tapes, and the movements
  of the input, work and query heads -/
  delta : Q → Sym → Sym → Sym → Q × Sym × Sym × Move × Move × Move
  /-- next state of a `flip` state, given the random bit read -/
  onFlip : Q → Bool → Q
  /-- next state of a `query` state, given the oracle's answer (`true` = accept) -/
  onAnswer : Q → Bool → Q

/-- Read cell `i` of a tape stored as a finite list (cells beyond the list are blank). -/
def readT (t : List Sym) (i : ℕ) : Sym := (t[i]?).getD none

/-- Write symbol `s` into cell `i` of a tape (extending with blanks if needed). -/
def writeT (t : List Sym) (i : ℕ) (s : Sym) : List Sym :=
  if i < t.length then t.set i s else t ++ List.replicate (i - t.length) none ++ [s]

/-- The bit string written on a tape: the cells `0, 1, …` up to the first blank. This is
the query (on the query tape) and the output (on the work tape) of a function computation. -/
def tapeContent (t : List Sym) : List Bool := (t.takeWhile Option.isSome).filterMap id

/-- A configuration (the input is fixed and passed separately). -/
structure Cfg (M : POTM) where
  q : M.Q
  inHead : ℕ
  work : List Sym
  workHead : ℕ
  qry : List Sym
  qryHead : ℕ

/-- Initial configuration: start state, all heads on cell 0, work and query tapes blank. -/
def initCfg (M : POTM) : Cfg M := ⟨M.start, 0, [], 0, [], 0⟩

/-- One ordinary step on input `x` (cells beyond `x` read as blank). -/
def stepCompute (M : POTM) (x : List Bool) (c : Cfg M) : Cfg M :=
  match M.delta c.q (x[c.inHead]?) (readT c.work c.workHead) (readT c.qry c.qryHead) with
  | (q', w, y, mi, mw, mq) =>
    { q := q', inHead := mi.apply c.inHead,
      work := writeT c.work c.workHead w, workHead := mw.apply c.workHead,
      qry := writeT c.qry c.qryHead y, qryHead := mq.apply c.qryHead }

/-- A stateless oracle (Definition 1.1(d)): it accepts each query (a bit string) with a
probability that depends on the query only.  In the machine semantics below, each call is
a fresh independent coin with this probability. -/
structure StatelessOracle where
  prob : List Bool → ℝ
  prob_nonneg : ∀ x, 0 ≤ prob x
  prob_le_one : ∀ x, prob x ≤ 1

/-- The oracle that rejects everything: running a machine with it is running it without an
oracle (a plain probabilistic algorithm can simulate this oracle itself). -/
def noOracle : StatelessOracle := ⟨fun _ => 0, fun _ => le_rfl, fun _ => zero_le_one⟩

/-- Value of a halted state for the output `out`. -/
def haltVal : Kind → Bool → ℝ
  | .accept, out => if out then 1 else 0
  | .reject, out => if out then 0 else 1
  | _, _ => 0

/-- Probability, over the independent uniform random bits and the independent oracle coins,
that the machine started in `c` halts within `N` steps with output `out`
(`true` = accept).  A random-bit read and an oracle call are one step each; given the query,
the oracle's answer is a coin with the query's acceptance probability, independent of
everything before. -/
def haltProb (M : POTM) (O : StatelessOracle) (x : List Bool) (out : Bool) :
    ℕ → Cfg M → ℝ
  | 0, c => haltVal (M.kind c.q) out
  | N + 1, c =>
    match M.kind c.q with
    | .accept => haltVal .accept out
    | .reject => haltVal .reject out
    | .compute => haltProb M O x out N (stepCompute M x c)
    | .flip =>
        (1 / 2) * haltProb M O x out N { c with q := M.onFlip c.q false } +
        (1 / 2) * haltProb M O x out N { c with q := M.onFlip c.q true }
    | .query =>
        O.prob (tapeContent c.qry) * haltProb M O x out N { c with q := M.onAnswer c.q true } +
        (1 - O.prob (tapeContent c.qry)) *
          haltProb M O x out N { c with q := M.onAnswer c.q false }

/-- Probability that `M` with oracle `O` on input `x` halts with output `out` (the increasing
limit of `haltProb … N`; it is at most `1`).  Non-halting runs count as neither output. -/
def outProb (M : POTM) (O : StatelessOracle) (x : List Bool) (out : Bool) : ℝ :=
  ⨆ N : ℕ, haltProb M O x out N (initCfg M)

/-- On every path (every sequence of random bits and every sequence of oracle answers,
whatever their probabilities), the machine started in `c` halts within `N` steps. -/
def haltsWithin (M : POTM) (x : List Bool) : ℕ → Cfg M → Prop
  | 0, c => (M.kind c.q = .accept) ∨ (M.kind c.q = .reject)
  | N + 1, c =>
    match M.kind c.q with
    | .accept => True
    | .reject => True
    | .compute => haltsWithin M x N (stepCompute M x c)
    | .flip => ∀ b : Bool, haltsWithin M x N { c with q := M.onFlip c.q b }
    | .query => ∀ b : Bool, haltsWithin M x N { c with q := M.onAnswer c.q b }

/-- Running time at most `T` (a real number): worst case over random bits and oracle
answers. -/
def RunsWithin (M : POTM) (x : List Bool) (T : ℝ) : Prop :=
  ∃ N : ℕ, (N : ℝ) ≤ T ∧ haltsWithin M x N (initCfg M)

/-- Polynomial time: one polynomial `P`, fixed with the machine, bounds the worst-case running
time on every input `x` by `P(|x|)`. -/
def PolyTime (M : POTM) : Prop :=
  ∃ P : Polynomial ℕ, ∀ x : List Bool, haltsWithin M x (P.eval x.length) (initCfg M)

/-- On every path the machine halts within `N` steps, and at the halt the work tape holds `y`
(function computation; the output does not depend on the random bits or oracle answers). -/
def outputsWithin (M : POTM) (x : List Bool) (y : List Bool) : ℕ → Cfg M → Prop
  | 0, c =>
    match M.kind c.q with
    | .accept => tapeContent c.work = y
    | .reject => tapeContent c.work = y
    | _ => False
  | N + 1, c =>
    match M.kind c.q with
    | .accept => tapeContent c.work = y
    | .reject => tapeContent c.work = y
    | .compute => outputsWithin M x y N (stepCompute M x c)
    | .flip => ∀ b : Bool, outputsWithin M x y N { c with q := M.onFlip c.q b }
    | .query => ∀ b : Bool, outputsWithin M x y N { c with q := M.onAnswer c.q b }

/-- "`f` can be computed from `n` in polynomial time": a machine, given `n` in binary,
writes `f n` within `P(n)` steps (polynomial in `n`, the value, not in its bit length). -/
def PolyTimeComputable (f : ℕ → List Bool) : Prop :=
  ∃ (M : POTM) (P : Polynomial ℕ), ∀ n : ℕ,
    outputsWithin M (encNat n) (f n) (P.eval n) (initCfg M)

/-! ## 4. GapSVP (Definition 1.1(b)) -/

/-- Probability that the output is the right answer to "is `v ≤ d`?" (accept = yes). -/
def correctProb (M : POTM) (O : StatelessOracle) (x : List Bool) (v d : ℝ) : ℝ :=
  if v ≤ d then outProb M O x true else outProb M O x false

/-- Input of the GapSVP problem: `n` in binary, the basis, and the rational `d`. -/
def gapInput {n : ℕ} (B : Fin n → Fin n → ℚ) (d : ℚ) : List Bool :=
  encNat n ++ encBasis B ++ encRat d

/-- `M` (with oracle `O`) solves GapSVP in rank `n` within `γ`: for every basis of a lattice
`L ⊂ ℚⁿ` of rank `n` and every rational `d > 0` with `λ₁(L) ≤ d` or `λ₁(L) > γ d`, the answer
(accept iff `λ₁(L) ≤ d`) is correct with probability at least `2/3`.  Nothing is required off
the promise. -/
def SolvesGapSVP (M : POTM) (O : StatelessOracle) (n : ℕ) (γ : ℝ) : Prop :=
  ∀ B : Fin n → Fin n → ℚ, LinearIndependent ℚ B → ∀ d : ℚ, 0 < d →
    (lambda1 B ≤ d ∨ lambda1 B > γ * d) →
      correctProb M O (gapInput B d) (lambda1 B) d ≥ 2 / 3

/-! ## 5. LWE (Definition 1.1(c)) and the advantage of a stateless oracle (Definition 1.1(d))

Elements of `ℤ_q` are represented by their representatives `0, …, q-1` (natural numbers);
`vecs n' q` is `ℤ_q^{n'}`. -/

/-- `ℤ_q^{n'}` as the vectors with entries in `{0, …, q-1}`. -/
def vecs (n' q : ℕ) : Finset (Fin n' → ℕ) := Fintype.piFinset fun _ => Finset.range q

/-- `m`-tuples of vectors of `ℤ_q^{n'}`. -/
def mats (m n' q : ℕ) : Finset (Fin m → Fin n' → ℕ) := Fintype.piFinset fun _ => vecs n' q

/-- Inner product (reduced mod `q` where it is used). -/
def ip {n' : ℕ} (a s : Fin n' → ℕ) : ℕ := ∑ j, a j * s j

/-- Probability of a set `S ⊆ ℝ` under the continuous Gaussian of width `s`, i.e. with density
proportional to `exp(-π x² / s²)` (normalized by its total integral). -/
def gaussMass (s : ℝ) (S : Set ℝ) : ℝ :=
  (∫ x in S, Real.exp (-Real.pi * x ^ 2 / s ^ 2)) / (∫ x, Real.exp (-Real.pi * x ^ 2 / s ^ 2))

/-- Probability that the integer nearest to a continuous Gaussian of width `s` is `≡ t mod q`
(the distribution `Ψ̄` of [Reg09]).  `round x = ⌊x + 1/2⌋` (ties up; ties have probability 0). -/
def roundedGaussMod (q : ℕ) (s : ℝ) (t : ℕ) : ℝ :=
  gaussMass s {x : ℝ | (round x : ℤ) % (q : ℤ) = (t : ℤ)}

/-- Encoding of a pair `(a, b) ∈ ℤ_q^{n'} × ℤ_q`. -/
def encSample {n' : ℕ} (ab : (Fin n' → ℕ) × ℕ) : List Bool :=
  (List.ofFn fun j => encNat (ab.1 j)).flatten ++ encNat ab.2

/-- Encoding of `m` pairs: this is the query given to the oracle. -/
def encSamples {m n' : ℕ} (S : Fin m → (Fin n' → ℕ) × ℕ) : List Bool :=
  (List.ofFn fun i => encSample (S i)).flatten

/-- Acceptance probability of `O` on `m` LWE samples: uniform secret `s`, uniform `aᵢ`,
independent rounded Gaussian errors `eᵢ` of width `α q`, pairs `(aᵢ, ⟨aᵢ, s⟩ + eᵢ mod q)`. -/
def lweAccept (n' m q : ℕ) (α : ℝ) (O : StatelessOracle) : ℝ :=
  ∑ s ∈ vecs n' q, ∑ A ∈ mats m n' q, ∑ E ∈ vecs m q,
    ((q : ℝ) ^ n')⁻¹ * ((q : ℝ) ^ (m * n'))⁻¹ *
      (∏ i, roundedGaussMod q (α * q) (E i)) *
      O.prob (encSamples fun i => (A i, (ip (A i) s + E i) % q))

/-- Acceptance probability of `O` on `m` independent uniform pairs. -/
def unifAccept (n' m q : ℕ) (O : StatelessOracle) : ℝ :=
  ∑ A ∈ mats m n' q, ∑ b ∈ vecs m q,
    ((q : ℝ) ^ (m * (n' + 1)))⁻¹ * O.prob (encSamples fun i => (A i, b i))

/-- The advantage of a stateless oracle on `LWE_{n',m,q,α}` (Definition 1.1(d)). -/
def lweAdvantage (n' m q : ℕ) (α : ℝ) (O : StatelessOracle) : ℝ :=
  |lweAccept n' m q α O - unifAccept n' m q O|

/-! ## 6. Regev's scheme and IND-CPA adversaries (Definition 8.1) -/

/-- Encryption of the bit `μ` with the public key `(A, b)` and the subset `S`:
`(∑_{i∈S} aᵢ, μ⌊q/2⌋ + ∑_{i∈S} bᵢ)` mod `q` (`q / 2` is `⌊q/2⌋`). -/
def regevEnc {m n' : ℕ} (q : ℕ) (A : Fin m → Fin n' → ℕ) (b : Fin m → ℕ) (S : Finset (Fin m))
    (μ : Bool) : (Fin n' → ℕ) × ℕ :=
  (fun j => (∑ i ∈ S, A i j) % q, ((if μ then q / 2 else 0) + ∑ i ∈ S, b i) % q)

/-- Decryption with the secret key `s` (for completeness; not used in the claims): `0` if
`b - ⟨a, s⟩` is closer to `0` than to `⌊q/2⌋` modulo `q`, and `1` otherwise. -/
def regevDec {n' : ℕ} (q : ℕ) (s : Fin n' → ℕ) (ct : (Fin n' → ℕ) × ℕ) : Bool :=
  let r : ℤ := ((ct.2 : ℤ) - (ip ct.1 s : ℤ)) % (q : ℤ)
  let dist (u v : ℤ) : ℤ := min ((u - v) % (q : ℤ)) ((v - u) % (q : ℤ))
  if dist r 0 < dist r ((q / 2 : ℕ) : ℤ) then false else true

/-- The input given to an adversary: the public parameters `n', m, q`, the public key
`(aᵢ, bᵢ)_{i ≤ m}` and the ciphertext. -/
def encPkCt {m n' : ℕ} (q : ℕ) (A : Fin m → Fin n' → ℕ) (b : Fin m → ℕ)
    (ct : (Fin n' → ℕ) × ℕ) : List Bool :=
  encNat n' ++ encNat m ++ encNat q ++ encSamples (fun i => (A i, b i)) ++ encSample ct

/-- Probability that the adversary (acceptance probability `adv` on each input string)
accepts a random public key with an encryption of `μ`: uniform secret, `m` LWE samples
with rounded Gaussian errors of width `α q`, uniformly random subset `S ⊆ {1, …, m}`. -/
def regevAccept (n' m q : ℕ) (α : ℝ) (adv : List Bool → ℝ) (μ : Bool) : ℝ :=
  ∑ s ∈ vecs n' q, ∑ A ∈ mats m n' q, ∑ E ∈ vecs m q, ∑ S : Finset (Fin m),
    ((q : ℝ) ^ n')⁻¹ * ((q : ℝ) ^ (m * n'))⁻¹ *
      (∏ i, roundedGaussMod q (α * q) (E i)) * ((2 : ℝ) ^ m)⁻¹ *
      adv (encPkCt q A (fun i => (ip (A i) s + E i) % q)
        (regevEnc q A (fun i => (ip (A i) s + E i) % q) S μ))

/-- IND-CPA advantage of the adversary machine `Adv` (a probabilistic algorithm, no oracle)
against the scheme in dimension `n'` with parameters `m, q, α`. -/
def indcpaAdvantage (n' m q : ℕ) (α : ℝ) (Adv : POTM) : ℝ :=
  |regevAccept n' m q α (fun x => outProb Adv noOracle x true) false -
    regevAccept n' m q α (fun x => outProb Adv noOracle x true) true|

/-! ## 7. Parameters -/

/-- `⌈log₂ n⌉` (natural-number ceiling of the real `log₂`). -/
def ceilLog2 (n : ℕ) : ℕ := ⌈Real.logb 2 (n : ℝ)⌉₊

/-- Corollary 1.4: `m = (kn + 1) n + 2n`. -/
def cor14m (k n : ℕ) : ℕ := (k * n + 1) * n + 2 * n

/-- Corollary 1.4: `α = 1 / (8 ⌈log₂ n⌉ √m)`. -/
def cor14alpha (k n : ℕ) : ℝ := 1 / (8 * (ceilLog2 n : ℝ) * Real.sqrt (cor14m k n : ℝ))

/-- The largest integer `k` with `⌈log₂ n⌉^k ≤ n^{c₀}` (bounded for `n ≥ 4`). -/
def kOf (c₀ n : ℕ) : ℕ := sSup {k : ℕ | ceilLog2 n ^ k ≤ n ^ c₀}

/-- Theorem 1.2: `T₀ = ln n + √(k ln ln n)`. -/
def T0_12 (n k : ℕ) : ℝ := Real.log n + Real.sqrt (k * Real.log (Real.log n))

/-- Theorem 1.3: `T₀ = ln n + √(k ln n)`. -/
def T0_13 (n k : ℕ) : ℝ := Real.log n + Real.sqrt (k * Real.log n)

/-- Input of Theorems 1.2 and 1.3: the numbers `n, q, k, m, p`, the rational `α²`, the basis,
and `d`. -/
def thmInput (n q k m p : ℕ) (a2 : ℚ) (B : Fin n → Fin n → ℚ) (d : ℚ) : List Bool :=
  encNat n ++ encNat q ++ encNat k ++ encNat m ++ encNat p ++ encRat a2 ++ encBasis B ++
    encRat d

/-! ## 8. The claims -/

/-- **Theorem 1.2.** -/
theorem reading_thm_1_2 (c : ℝ) (hc : 1 ≤ c) :
    ∃ (C : ℝ) (P : Polynomial ℕ) (M : POTM),
      ∀ (n q k m p : ℕ) (α : ℝ) (a2 : ℚ),
        3 ≤ n → 2 ≤ q → 1 ≤ k → 1 ≤ m → 1 ≤ p → 0 < α → α < 1 → ((a2 : ℚ) : ℝ) = α ^ 2 →
        (k : ℝ) ≤ (n : ℝ) ^ c → (m : ℝ) ≤ (n : ℝ) ^ c → (p : ℝ) ≤ (n : ℝ) ^ c →
        1 / α ≤ (n : ℝ) ^ c → α * q ≥ (2 : ℝ) ^ ((n : ℝ) / 2) →
        ∀ B : Fin n → Fin n → ℚ, LinearIndependent ℚ B → ∀ d : ℚ, 0 < d →
        ∀ O : StatelessOracle, lweAdvantage (k * n) m q α O ≥ 1 / (p : ℝ) →
          ((lambda1 B ≤ d ∨
              lambda1 B > C * Real.sqrt k * n * T0_12 n k *
                (T0_12 n k / α) ^ ((1 : ℝ) / k) * d) →
            correctProb M O (thmInput n q k m p a2 B d) (lambda1 B) d ≥ 2 / 3) ∧
          RunsWithin M (thmInput n q k m p a2 B d)
            (((n : ℝ) * Real.log n ^ k) ^ C *
              ((P.eval (thmInput n q k m p a2 B d).length : ℕ) : ℝ)) := by
  sorry

/-- **Theorem 1.3.** -/
theorem reading_thm_1_3 (c : ℝ) (hc : 1 ≤ c) :
    ∃ (C : ℝ) (P : Polynomial ℕ) (M : POTM),
      ∀ (n q k m p : ℕ) (α : ℝ) (a2 : ℚ),
        3 ≤ n → 2 ≤ q → 1 ≤ k → 1 ≤ m → 1 ≤ p → 0 < α → α < 1 → ((a2 : ℚ) : ℝ) = α ^ 2 →
        (k : ℝ) ≤ (n : ℝ) ^ c → (m : ℝ) ≤ (n : ℝ) ^ c → (p : ℝ) ≤ (n : ℝ) ^ c →
        1 / α ≤ (n : ℝ) ^ c → α * q ≥ (2 : ℝ) ^ ((n : ℝ) / 2) →
        ∀ B : Fin n → Fin n → ℚ, LinearIndependent ℚ B → ∀ d : ℚ, 0 < d →
        ∀ O : StatelessOracle, lweAdvantage (k * n) m q α O ≥ 1 / (p : ℝ) →
          ((ndmin B ≤ d ∨
              ndmin B > C * Real.sqrt ((k : ℝ) * n) * T0_13 n k *
                (T0_13 n k / α) ^ ((1 : ℝ) / k) * d) →
            correctProb M O (thmInput n q k m p a2 B d) (ndmin B) d ≥ 2 / 3) ∧
          RunsWithin M (thmInput n q k m p a2 B d)
            ((n : ℝ) ^ (C * k) * ((P.eval (thmInput n q k m p a2 B d).length : ℕ) : ℝ)) := by
  sorry

/-- **Corollary 1.4 (a)** (`k` fixed).  `C` depends on `c` and `k` only, so it is chosen
before the adversary; the algorithm may depend on the adversary. -/
theorem reading_cor_1_4a (c : ℝ) (hc : 1 ≤ c) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ Adv : POTM, PolyTime Adv →
      Set.Infinite {n : ℕ | 4 ≤ n ∧
        indcpaAdvantage (k * n) (cor14m k n) (2 ^ n) (cor14alpha k n) Adv ≥ (n : ℝ) ^ (-c)} →
      ∃ M : POTM, PolyTime M ∧
        Set.Finite {n : ℕ | 4 ≤ n ∧
          indcpaAdvantage (k * n) (cor14m k n) (2 ^ n) (cor14alpha k n) Adv ≥ (n : ℝ) ^ (-c) ∧
          ¬ SolvesGapSVP M noOracle n
              (C * (n : ℝ) ^ (1 + (1 : ℝ) / k) * Real.log n ^ (1 + (2 : ℝ) / k))} := by
  sorry

/-- **Corollary 1.4 (b)** (`k = k(n)` the largest integer with `⌈log₂ n⌉^k ≤ n^{c₀}`).
`C` depends on `c` and `c₀` only. -/
theorem reading_cor_1_4b (c : ℝ) (hc : 1 ≤ c) (c₀ : ℕ) (hc₀ : 1 ≤ c₀) :
    ∃ C : ℝ, ∀ Adv : POTM, PolyTime Adv →
      Set.Infinite {n : ℕ | 4 ≤ n ∧
        indcpaAdvantage (kOf c₀ n * n) (cor14m (kOf c₀ n) n) (2 ^ n)
          (cor14alpha (kOf c₀ n) n) Adv ≥ (n : ℝ) ^ (-c)} →
      ∃ M : POTM, PolyTime M ∧
        Set.Finite {n : ℕ | 4 ≤ n ∧
          indcpaAdvantage (kOf c₀ n * n) (cor14m (kOf c₀ n) n) (2 ^ n)
            (cor14alpha (kOf c₀ n) n) Adv ≥ (n : ℝ) ^ (-c) ∧
          ¬ SolvesGapSVP M noOracle n
              (C * n * Real.log n ^ ((3 : ℝ) / 2 + 1 / (c₀ : ℝ)))} := by
  sorry

/-- **Corollary 8.3** (polynomial moduli).  `n' = (kn + 3) n` with `k = kOf c₀ n`.
`C` depends on `c, c', c₀` only, so it is chosen before `q', m', β`; the machine may depend on
them (it computes them). -/
theorem reading_cor_8_3 (c c' : ℝ) (hc : 0 < c) (hc' : 0 ≤ c') (c₀ : ℕ) (hc₀ : 1 ≤ c₀) :
    ∃ C : ℝ, ∀ (q' m' : ℕ → ℕ) (β : ℕ → ℝ) (β2 : ℕ → ℚ),
      (∀ᶠ n in Filter.atTop,
        1 ≤ q' n ∧ q' n ≤ 2 ^ n ∧ 1 ≤ m' n ∧ (m' n : ℝ) ≤ (n : ℝ) ^ c' ∧
        β n ^ 2 = ((β2 n : ℚ) : ℝ) ∧ (n : ℝ) ^ (-c) ≤ β n ∧ β n < 1 ∧
        β n * q' n ≥ 2 * Real.sqrt ((n : ℝ) * ((kOf c₀ n * n + 3) * n : ℕ))) →
      PolyTimeComputable (fun n => encNat (q' n)) →
      PolyTimeComputable (fun n => encNat (m' n)) →
      PolyTimeComputable (fun n => encRat (β2 n)) →
      ∃ M : POTM, PolyTime M ∧
        ∀ᶠ n in Filter.atTop, ∀ O : StatelessOracle,
          lweAdvantage ((kOf c₀ n * n + 3) * n) (m' n) (q' n) (β n) O ≥ (n : ℝ) ^ (-c') →
            SolvesGapSVP M O n (C * n * Real.log n ^ ((3 : ℝ) / 2 + (1 + c) / (c₀ : ℝ))) := by
  sorry

end ReaderLat4A

end

/-!
# Ambiguities, choices, and why they make no claim easier

## Machine model (Section 1.4, Appendix A)
* "A machine is a probabilistic oracle Turing machine with a tape of independent uniform
  random bits and a tape for queries; a call to the oracle is one step."  `POTM` has a FINITE
  state set (`Fintype Q`; an infinite control would allow table look-up), a read-only two-way
  input tape, one read-write work tape, a read-write query tape, and the random tape.  Every
  `compute` step reads one symbol under each head, writes one symbol on the work and query
  tapes and moves each head by at most one cell: no step does unbounded arithmetic or reads
  the whole input.  Real numbers are never stored (only bits).  One work tape instead of
  several changes the time by at most a square, absorbed in `(n (ln n)^k)^C`, `n^{Ck}` and the
  "polynomial" (C is existential), so the model is not too weak; the machine can read the
  whole input (the input head moves freely and reads blank past the end) and write any query.
* Random tape: one-way, each `flip` step consumes a fresh bit; this is a coin flip with
  probability 1/2, independent of everything else (`haltProb` averages the two branches).
  A two-way random tape would let a machine re-read bits, which it can equally do by copying
  them to the work tape; the one-way model is no stronger.
* Oracle call: the query is the bit string on the query tape from cell 0 up to the first blank
  (`tapeContent`).  The call takes one step; the query tape is NOT erased by the call (no free
  erasure); the machine erases it itself if it wants to.  The query length is bounded by the
  number of steps spent writing it, so the time measure does not ignore query lengths.
* Oracle answers: `haltProb` branches on the answer with weight `O.prob(query)` /
  `1 - O.prob(query)`, at each call afresh: given the query, the answer is independent of the
  earlier answers and of the random bits, and it reveals only accept/reject (Definition 1.1(d)).
  The oracle is a fixed function `List Bool → [0,1]` quantified OUTSIDE the probability (the
  probability is over the machine's random bits and the oracle's coins).  It is quantified
  after the input (it may depend on the lattice), as in "Given … a stateless oracle …".
* Probability of an output: `outProb = ⨆_N haltProb N`, the probability of halting with that
  output (non-halting runs are failures).  `haltProb N` is nondecreasing in `N` and ≤ 1, so the
  supremum is a genuine limit, not a junk value.
* Running time: worst case over ALL random-bit sequences and ALL oracle-answer sequences
  (`haltsWithin`), whatever their probabilities (even answers of probability 0).  This is the
  strongest standard choice (stronger than expected time, or time on paths of positive
  probability), so it cannot make a claim easier; a machine meeting an expected or
  high-probability bound can be clocked, losing a small probability that amplification
  repairs.  `RunsWithin M x T` asks for `N ≤ T` steps (T real).
* "In time T, times a polynomial in the bit length of the input": `T · P(ℓ)` with
  `P : Polynomial ℕ` chosen together with `C` and the machine, BEFORE the instance
  (∃ C P M, ∀ instance).  The time bound is required on every instance satisfying the
  parameter hypotheses, also off the lattice promise (the algorithm must not run longer when
  the promise fails; its answer is then unconstrained).
* Polynomial time (adversary, Corollary 1.4 algorithm, Corollary 8.3 machine): one polynomial
  in the input length, worst case over random bits and oracle answers, on ALL bit strings.
* "Probabilistic algorithm" without oracle = `POTM` run with `noOracle` (rejects everything):
  a machine can simulate that oracle, so this adds no power.
* "Computed from n in polynomial time" (Corollary 8.3): a machine given `n` in binary writes
  the value (`encNat (q' n)`, `encNat (m' n)`, `encRat (β2 n)`) on its work tape within `P(n)`
  steps on every path; polynomial in `n` (not in log n: `q'` may need `n` bits).  Required for
  ALL `n`; the paper only fixes `q', m', β` for large `n`, but a function computable for large
  `n` can be modified on finitely many `n` (hard-wired threshold) to be computable for all `n`
  without changing the conclusion, which concerns large `n` only.

## Input encoding (Appendix A)
* Integers in binary (sign bit + `Nat.bits`, least-significant first), rationals as reduced
  fractions (numerator, denominator), α given by the rational α² (`a2` with `(a2:ℝ) = α²`),
  every number self-delimited (`selfDelim`: 2 bits per bit, plus 2).  The bit length is the
  length of the list, at most 2·(paper's bit count) + O(number of numbers), and at least the
  paper's bit count; polynomially equivalent, so "times a polynomial in the bit length" is
  unaffected.
* The input of Theorems 1.2 / 1.3 is (n, q, k, m, p, α², basis, d) ("Given these numbers, a
  basis …, a rational d > 0").  The input of GapSVP (Corollaries 1.4, 8.3) is (n, basis, d).
* Oracle queries for `LWE_{n',m,q,α}` are `encSamples` of the `m` pairs (entries as their
  representatives in `{0,…,q−1}`, binary, self-delimited).  The oracle is an arbitrary function
  on all bit strings, so any other injective, efficiently computable encoding gives an
  equivalent statement.  Adversary inputs are `(n', m, q, public key, ciphertext)`: the public
  parameters of the scheme are public (and here determined by `n`).

## Lattices
* Basis: `B : Fin n → Fin n → ℚ`, rows are the basis vectors in `ℚⁿ`; "rank n" is
  `LinearIndependent ℚ B` (equivalently over ℝ).  `λ₁` = sInf over nonzero lattice vectors of
  the Euclidean norm (attained; nonempty set for n ≥ 1, bounded below by 0).
* `nd(U) = (√det Gram)^{1/r}`; `ndmin` = sInf over all `r ≥ 1` and all linearly independent
  families of `r` lattice vectors (= over all sublattices `U ≠ 0`, since `nd` is a basis
  invariant and every nonzero subgroup of `L` has such a basis).  The minimum is attained.
  `gramDet ≥ 0` so `Real.sqrt` and `rpow` see nonnegative arguments.
* GapSVP promise and output: answer "yes" (accept) iff `λ₁ ≤ d`; required only when
  `λ₁ ≤ d ∨ λ₁ > γ d`; nothing is required off the promise.  Definition 1.1(b) assumes γ ≥ 1;
  in the claims γ = C·(…) with C existential.  If C were taken ≤ 0 or γ < 1, the "yes" side
  has priority (`correctProb` checks `λ₁ ≤ d` first) and the promise only grows, so the problem
  becomes HARDER (closer to exact SVP); no loophole.

## LWE, Gaussians, Regev's scheme
* Rounded Gaussian of width `αq`: density ∝ exp(−πx²/(αq)²), normalized by its integral
  (`gaussMass`), rounded to the nearest integer by `round x = ⌊x + 1/2⌋` (ties up); ties are
  the half-integers, a null set for the Gaussian, so the tie rule does not matter.  Then reduced
  mod `q` (`Int.emod`, values in `[0,q)` for q ≥ 1).  The density is literal rather than via
  `gaussianReal` (whose variance would be `(αq)²/(2π)`).
* LWE distribution: secret `s` uniform in ℤ_q^{n'}, `aᵢ` uniform, errors independent, all
  mutually independent; the pairs are `(aᵢ, ⟨aᵢ,s⟩ + eᵢ mod q)`.  Uniform: `m` independent
  uniform pairs.  Both are finite sums with the exact weights `q^{-n'}`, `q^{-mn'}`, `∏ ψ`.
  Advantage = |difference of the acceptance probabilities| (`lweAdvantage`).
* Regev's scheme (Definition 8.1): secret key uniform, public key `m` LWE samples with errors
  `rd(eᵢ)`, `eᵢ` continuous Gaussians of width αq (same distribution as LWE); encryption with a
  uniform subset `S ⊆ {1..m}` (weight `2^{-m}`), `μ⌊q/2⌋` with `⌊q/2⌋ = q / 2` in ℕ.  The
  adversary's advantage is |P(accept | μ=0) − P(accept | μ=1)| over key, encryption and the
  adversary's randomness.  Decryption is defined (`regevDec`) but not used by the claims.

## Quantifiers
* Thm 1.2 / 1.3: ∀ c ≥ 1, ∃ C, ∃ polynomial, ∃ ONE machine serving all n, q, k, m, p, α
  (they are part of the input), ∀ parameters satisfying the hypotheses, ∀ basis, ∀ d > 0,
  ∀ stateless oracle with advantage ≥ 1/p on LWE_{kn,m,q,α}: [promise → P(correct) ≥ 2/3] ∧
  [time bound].  C may depend on c only.
* Cor 1.4: "C depends on c and on k or c₀ only": ∃ C is placed BEFORE the adversary; the
  algorithm (∃ M) after it.  The adversary is one uniform machine for all n.  "for infinitely
  many n" = `Set.Infinite` of the set S of n ≥ 4 with advantage ≥ n^{−c}; "for all but finitely
  many of these n" = the set of n ∈ S where M fails to solve GapSVP within γ(n) is finite.
  Part (a): k a fixed natural ≥ 1 (a hypothesis of the theorem).  Part (b): k = kOf c₀ n.
* Cor 8.3: ∀ c > 0, c' ≥ 0, integer c₀ ≥ 1, ∃ C (depends on c, c', c₀ only), ∀ q', m', β (β²
  rational) satisfying the bounds for all sufficiently large n (`∀ᶠ … atTop`) and computable in
  polynomial time, ∃ PPT oracle machine, ∀ᶠ n, ∀ stateless oracle with advantage ≥ n^{−c'} on
  LWE_{n',m',q',β}: the machine with that oracle solves GapSVP in rank n within
  C n (ln n)^{3/2+(1+c)/c₀}.  `n' = (kn + 3) n` with k as in Cor 1.4(b).  "positive integers"
  is `1 ≤ q' n`, `1 ≤ m' n`.

## Real / natural-number details and junk values
* `ln = Real.log`, `log₂ = Real.logb 2`, `⌈·⌉ = Nat.ceil` (for n ≥ 4, logb 2 n ≥ 2 > 0, so the
  ceiling is the true one); `n^{1+1/k}`, `n^{−c}`, `(ln n)^{1+2/k}`, `(ln n)^{3/2+1/c₀}`,
  `(T₀/α)^{1/k}`, `n^{Ck}`, `(·)^C` are `Real.rpow` with POSITIVE bases (n ≥ 3, ln n > 1,
  T₀ > 0, α > 0), and all exponents use real division `(1:ℝ)/k` — no natural-number division
  `1/k = 0`.  `(ln n)^k` in Thm 1.2 is a natural power.  `2^{n/2}` is `(2:ℝ)^((n:ℝ)/2)`, the
  real power, also for odd n.  `√k`, `√(kn)` are `Real.sqrt` of nonnegatives.
* `Real.log (Real.log n)` for n ≥ 3: ln 3 ≈ 1.0986 > 1, so ln ln n > 0 and the square root in
  T₀ of Thm 1.2 sees a positive argument; for n = 1, 2 it would be junk, excluded by n ≥ 3.
* Division by 0: `1/α` with α > 0; `((q:ℝ)^n')⁻¹` with q ≥ 2 (Thm 1.2/1.3), q = 2^n (Cor 1.4),
  q' ≥ 1 for large n (Cor 8.3; the conclusion only concerns large n); `1/p` with p ≥ 1;
  `1/(c₀:ℝ)` with c₀ ≥ 1; `cor14alpha` has denominator 8⌈log₂ n⌉√m > 0 for n ≥ 4.
* ℕ subtraction: only `Move.apply` (head at cell 0 stays) and `writeT` (`i - length` used only
  when `i ≥ length`).  `q / 2` is the intended ⌊q/2⌋.
* `kOf` uses `sSup` on ℕ: for n ≥ 4, ⌈log₂ n⌉ ≥ 2, so the set {k | ⌈log₂ n⌉^k ≤ n^{c₀}} is finite
  and contains 0 and 1, and `sSup` is its true maximum (≥ 1, as "k(n) ≥ 1" requires).  For
  n < 4 it would be junk (possibly 0), but every claim restricts to n ≥ 4 or large n.
* `sInf` in `lambda1`/`ndmin`: sets nonempty (n ≥ 3) and bounded below by 0, so no junk.
* `gaussMass`: the integrand is integrable (Gaussian), so the Bochner integrals are genuine;
  the normalizer equals αq > 0.
* `outProb`: bounded by 1, so the `iSup` is not the junk value 0 of an unbounded family.

## Possible issues with the printed statements
* Theorem 1.2/1.3 state the time with `(ln n)^k` and `n^{Ck}` while k ≤ n^c may be large; this
  is as printed.  Corollary 1.4's hypothesis "for infinitely many n" is only needed for the
  conclusion to be non-vacuous; it is kept.  No statement looked ill-posed as printed.
-/
