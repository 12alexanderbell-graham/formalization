import Mathlib

open MeasureTheory ProbabilityTheory

namespace ReaderLat3G

/-! ## Encodings (self-delimiting, over the alphabet `Bool`)

Every symbol of the working alphabet {0,1,sep} is written with two bits (00, 01, 10), so the
code of a natural number is its binary digits followed by a separator: prefix-free.  Integers
get a sign symbol first; rationals are numerator, then denominator, both in binary, in lowest
terms (`ℚ.num`, `ℚ.den`).  This is the paper's convention (p. 12, Section 1.1): "The bit length
of a rational number, vector or matrix, or of a list of these, is the number of bits of its
binary encoding."  Our length differs from any other reasonable binary encoding by a constant
factor plus a polynomial, which is immaterial for "polynomial time". -/

/-- code of a natural number: binary digits (little endian, 2 bits per digit), then a separator. -/
def encNat (n : ℕ) : List Bool :=
  ((Nat.digits 2 n).flatMap fun d => if d = 1 then [false, true] else [false, false]) ++
    [true, false]

/-- code of an integer: sign symbol then magnitude. -/
def encInt (z : ℤ) : List Bool :=
  (if z < 0 then [false, true] else [false, false]) ++ encNat z.natAbs

/-- code of a rational in lowest terms: numerator then denominator. -/
def encRat (r : ℚ) : List Bool := encInt r.num ++ encNat r.den

/-- The input of the algorithm: the LWE instance `(A, b)` with modulus `q`, and `z_1,…,z_N`.
Header `k, N, q`; then the entries of `A` row by row (as natural numbers in `[0,q)`);
then `b_1,…,b_N` as rationals; then the `N` vectors `z_i ∈ ℤ^N`.  Nothing else
(no `α`, `γ`, `ε`, `C`, no number of digits): "the algorithm is given the instance and
`z_1,…,z_N`" (Theorem C, p. 53).  Every part has a length known from the header, and every
number is prefix-free, so the concatenation is uniquely decodable. -/
def encInput (k N q : ℕ) (A : Fin k → Fin N → Fin q) (b : Fin N → ℚ)
    (z : Fin N → Fin N → ℤ) : List Bool :=
  encNat k ++ encNat N ++ encNat q ++
    (List.finRange k).flatMap (fun j => (List.finRange N).flatMap fun i => encNat (A j i).val) ++
    (List.finRange N).flatMap (fun i => encRat (b i)) ++
    (List.finRange N).flatMap (fun i => (List.finRange N).flatMap fun c => encInt (z i c))

/-- the code of the answer: the secret `s ∈ ℤ_q^k` as `k` natural numbers in `[0,q)`. -/
def encSecret {k q : ℕ} (s : Fin k → Fin q) : List Bool :=
  (List.finRange k).flatMap fun j => encNat (s j).val

/-! ## SIVP_γ for the q-ary lattice Λ⊥(A) -/

/-- Euclidean norm of an integer vector. (`Real.sqrt` of a sum of squares: never negative.) -/
noncomputable def vecNorm {N : ℕ} (v : Fin N → ℤ) : ℝ := Real.sqrt (∑ c, ((v c : ℤ) : ℝ) ^ 2)

/-- `v ∈ Λ⊥(A) = {z ∈ ℤ^N : A z = 0 in ℤ_q^k}` (Definition 1.3 and the sentence after it,
p. 14).  `A j c` is the entry in row `j < k`, column `c < N`; `a_c` is the column. -/
def inLattice {k N q : ℕ} (A : Fin k → Fin N → Fin q) (v : Fin N → ℤ) : Prop :=
  ∀ j, (∑ c, ((A j c).val : ℤ) * v c) ≡ 0 [ZMOD q]

/-- `z_1,…,z_N` is a solution of SIVP_γ for `Λ⊥(A)` (p. 14: "SIVP_γ asks for n linearly
independent vectors of L of norm at most γ λ_n(L)", here n = N, the lattice has full rank N
because it contains `qℤ^N`): the `z_i` are lattice vectors, linearly independent, and
`‖z_i‖ ≤ γ λ_N(Λ⊥(A))` for all `i`.  We avoid `sInf`: `λ_N` is the infimum of the set `S` of
radii `r` such that the lattice has `N` independent vectors of norm `≤ r`; for `γ > 0`,
"`x ≤ γ · inf S`" is equivalent to "`x ≤ γ r` for all `r ∈ S`" (`S` is nonempty, as `q e_i`
give `r = q`, and bounded below, so the infimum is a real number, attained). -/
def IsSIVPSolution {k N q : ℕ} (γ : ℝ) (A : Fin k → Fin N → Fin q)
    (z : Fin N → Fin N → ℤ) : Prop :=
  (∀ i, inLattice A (z i)) ∧
  LinearIndependent ℝ (fun i => fun c => ((z i c : ℤ) : ℝ)) ∧
  ∀ r : ℝ, (∃ v : Fin N → Fin N → ℤ, (∀ i, inLattice A (v i)) ∧
      LinearIndependent ℝ (fun i => fun c => ((v i c : ℤ) : ℝ)) ∧ ∀ i, vecNorm (v i) ≤ r) →
    ∀ i, vecNorm (z i) ≤ γ * r

/-! ## LWE instance with secret `s`, errors `ν_α`, truncation -/

/-- The noise distribution `ν_ς` on `ℝ` (p. 14-15): density `ς⁻¹ ρ_ς(x) = ς⁻¹ exp(-π x²/ς²)`,
i.e. the real Gaussian with mean 0 and standard deviation `ς/√(2π)` (variance `ς²/(2π)`),
as the paper says on p. 20 ("the errors have standard deviation ς/√(2π)").  Mathlib's
`gaussianReal 0 v` has density `(2π v)^{-1/2} exp(-x²/(2v))`; with `v = ς²/(2π)` this is
exactly the density above.  For `ς > 0` the variance is positive, so the measure is the true
Gaussian (the `toNNReal` clamp and the degenerate Dirac case at variance 0 never occur). -/
noncomputable def nu (ς : ℝ) : Measure ℝ := gaussianReal 0 (ς ^ 2 / (2 * Real.pi)).toNNReal

/-- truncation to `d` binary digits of a number mod 1 (p. 19, Def. 3.1(a): "The numbers
`b_i ∈ [0,1)` are truncated to a fixed number of binary digits"): the representative of
`x` in `[0,1)` is `Int.fract x`, and truncation is rounding down to a multiple of `2^{-d}`. -/
noncomputable def trunc (d : ℕ) (x : ℝ) : ℚ := ((⌊(2 : ℝ) ^ d * Int.fract x⌋ : ℤ) : ℚ) / 2 ^ d

/-- the `i`-th truncated LWE sample value `b_i = trunc_d(⟨a_i,s⟩/q + e_i mod 1)`,
for the column `a_i = (A j i)_j`, the secret `s` and the (real) error `e_i`. -/
noncomputable def bVal {k N q : ℕ} (d : ℕ) (A : Fin k → Fin N → Fin q) (s : Fin k → Fin q)
    (e : Fin N → ℝ) (i : Fin N) : ℚ :=
  trunc d (((∑ j, (A j i).val * (s j).val : ℕ) : ℝ) / q + e i)

/-- The probability, over the instance and `z_1,…,z_N`, that `f` fails to output the secret.

The joint law of `(A, z, e)` is: `A` uniform on `ℤ_q^{k×N}` (sum with weight `1/q^{kN}`);
given `A`, `z` has law `κ A` (a probability mass function on `(ℤ^N)^N`, countable) and the
error vector `e ∈ ℝ^N` has law `ν_α^{⊗N}` (independent coordinates), independent of `z`.
This *is* "`z` is conditionally independent of the errors given `A`", together with
"errors independent of `A`, i.i.d. `ν_α`" from Definition 3.1(a): every law on
`(A, z, e)` with these marginal properties and the conditional independence has this form
(`κ A` is the conditional law of `z` given `A`; each `A` has positive probability).  The
secret `s` is fixed (arbitrary, universally quantified outside), and `κ` may depend on it.
The failure event is `f (encoded input) ≠ encoded secret`; its measure is the (outer)
measure of the set of error vectors, summed over `A` and `z`. -/
noncomputable def failProb {k N q : ℕ} (d : ℕ) (α : ℝ) (s : Fin k → Fin q)
    (κ : (Fin k → Fin N → Fin q) → PMF (Fin N → Fin N → ℤ)) (f : List Bool → List Bool) :
    ENNReal :=
  ∑ A : Fin k → Fin N → Fin q,
    (Fintype.card (Fin k → Fin N → Fin q) : ENNReal)⁻¹ *
      ∑' z : Fin N → Fin N → ℤ, (κ A z) *
        (Measure.pi (fun _ : Fin N => nu α))
          {e : Fin N → ℝ | f (encInput k N q A (bVal d A s e) z) ≠ encSecret s}

/-- **Theorem C** (p. 53), read literally.

* one absolute constant `C > 0` and one deterministic classical algorithm `f`
  (a Mathlib `TM2` Turing machine with polynomial `time`, run on the bit string
  `encInput …`; `id` encodings: the machine's input is the bit list itself);
* for all `N, k, q, α, γ, ε` with the printed hypotheses, every truncation length `d`
  (`d ≥ log₂(C N/α)` digits), every secret `s`, and every conditional law `κ` of `z` given `A`
  supported on SIVP_γ solutions: failure probability `≤ ε + 2^{-N/8}`. -/
theorem reading_thm_C :
    ∃ C : ℝ, 0 < C ∧ ∃ f : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) id f) ∧
      ∀ (N k q : ℕ) (α γ ε : ℝ),
        C ≤ N → 1 ≤ k → (k : ℝ) ≤ 3 / 4 * N → 2 ≤ q →
        C * Real.sqrt N ≤ (q : ℝ) ^ ((k : ℝ) / N) →
        Real.logb 2 q ≤ (2 : ℝ) ^ N →
        0 < α → 1 ≤ γ → 0 < ε → ε < 1 →
        C * γ * Real.sqrt (N * Real.log (N / ε)) * (q : ℝ) ^ ((k : ℝ) / N) ≤ 1 / α →
        ∀ d : ℕ, Real.logb 2 (C * N / α) ≤ d →
        ∀ (s : Fin k → Fin q) (κ : (Fin k → Fin N → Fin q) → PMF (Fin N → Fin N → ℤ)),
          (∀ A z, z ∈ (κ A).support → IsSIVPSolution γ A z) →
          failProb d α s κ f ≤ ENNReal.ofReal (ε + (2 : ℝ) ^ (-(N : ℝ) / 8)) := sorry

end ReaderLat3G

/-! # Comments: choices, hypotheses' witnesses, junk values, ambiguities

## Algorithm model
`f : List Bool → List Bool` together with `Nonempty (TM2ComputableInPolyTime id id f)`:
Mathlib's `FinTM2` (a finite multi-stack Turing machine, finite alphabets, finite states)
that on every bit list `l` halts with `f l` on its output stack within `time.eval l.length`
steps, `time` a polynomial in `ℕ[X]`.  The machine is existentially quantified before `N, k,
q, …`, so it is one fixed finite object serving all parameters and inputs, and it never sees
`α, γ, ε, C`.  It is deterministic: the probability in Theorem C is "over the instance and
`z_1,…,z_N`" only (the algorithm of the proof is Peikert's inversion + Babai rounding, which
is deterministic); a randomized algorithm is not what is printed.  Time is the number of
TM steps (a unit-cost step model of a real RAM is not used; poly-time is robust under this
change), polynomial in the bit length of the encoded input, as paper Section 1.2 / 1.1 say
("polynomial in the bit lengths of the instance"; bit length = number of bits of the binary
encoding of rationals, vectors, matrices).  Real numbers `α, γ, ε` are not inputs.

## Input
The algorithm is "given the instance and `z_1..z_N`": `q`, `A`, the truncated `b_i` (as
dyadic rationals in lowest terms, so the number of digits is implicit in the denominators,
exactly as a rational's bit length counts), and the `z_i`.  `k, N` are in the header (they
are determined by the shapes).  The header and the matrix entries are explicit so that the
encoding is injective and prefix-free.  Giving the algorithm less (no `α`) is the literal
reading and makes the claim no weaker than printed.  Note `log q ≤ 2^N`, so `q` may have
exponentially many bits; the input is then correspondingly long: no relation to `N` is assumed.

## Probability
Probability space: `A` uniform, `z ~ κ(A)`, `e ~ ν_α^N` independent given `A`; `b` is a
function of `(A, s, e)` and `d`.  "Arbitrary secret" = a fixed `s`, universally quantified
(any prior on `s` is a mixture, covered).  The errors are the real `e_i ~ ν_α` of Def. 3.1(a)
(not their classes mod 1); conditional independence is taken for these (literal; this is a
stronger hypothesis on `z` than independence from `e mod 1`, which makes the claim no
stronger than printed).  `κ` may depend on `s`, `α`, etc. (all fixed before).
Failure: `f(input) ≠ encSecret s`; the algorithm must output the canonical code (fine, it is
a fixed machine).  The bound `ε + 2^{-N/8}` is `ENNReal.ofReal (ε + 2 ^ (-N/8))` (rpow with
positive base 2).  The set of failing `e` is measurable but we use the outer measure anyway.

## Satisfiability of each hypothesis
* `C ≤ N, 1 ≤ k ≤ 3N/4, 2 ≤ q, q^{k/N} ≥ C√N, log q ≤ 2^N, 1/α ≥ C γ √(N ln(N/ε)) q^{k/N}`:
  e.g. `k = ⌊N/2⌋`, `q = ⌈C² N⌉`-ish (then `q^{k/N} ≈ C√N`·const), `α` tiny, `γ = 1`: all
  hold for large `N` (some constant adjustment of q), and `α` as small as needed; `ε = 1/2`.
* `d ≥ log₂(C N/α)`: take `d = ⌈log₂(CN/α)⌉` (or any larger natural).
* `κ` supported on SIVP_γ solutions: `κ A = PMF.pure z_A` where `z_A` is any family of `N`
  independent lattice vectors of norms `λ_1,…,λ_N` (exists: Λ⊥(A) is a discrete full-rank
  lattice, minima attained; norms `≤ λ_N ≤ γ λ_N`).  `κ A` may also mix such solutions with
  extra randomness, or be an arbitrary SIVP_γ oracle's output distribution (countable support).
* `s : Fin k → Fin q`: `Fin q` is nonempty since `q ≥ 2`.

## Junk values
* `Real.sqrt N`, `Real.sqrt (N ln(N/ε))`: `N ≥ C > 0`, and `k ≥ 1`, `k ≤ 3N/4` force `N ≥ 2`; `ε < 1`
  so `N/ε > 1` and `ln(N/ε) > 0`: the radicand is positive, no clamp.
* `Real.logb 2 q`: `q ≥ 2`. `Real.logb 2 (C N / α)`: `C, N, α > 0` so the argument is positive
  (it may be < 1: then the log is negative and any `d` works, as in the paper's inequality).
* `(q:ℝ) ^ (k/N)`: rpow with base `q ≥ 2 > 0`, and `N ≥ 2`, so no `0^0` or `x/0`.
* `(2:ℝ) ^ (-N/8)`: base 2 > 0.  `1 / α`: `α > 0`.  `Real.log` only at `N/ε > 1`.
* ℕ subtraction: none used.  `Nat.digits 2 0 = []`, so `encNat 0` is just the separator (fine,
  still prefix-free).  `sInf`: none (SIVP's `λ_N` avoided by the `∀ r` form, valid for γ>0).
* `trunc`: `Int.fract x ∈ [0,1)`, `⌊2^d fract⌋ ∈ [0, 2^d)`; no division by 0 (`2^d ≠ 0`).
* `nu α`: variance `α²/(2π) > 0`; `toNNReal` does not clamp.
* `(Fintype.card …)⁻¹` in `ENNReal`: the card is a positive finite number (`q ≥ 2`).

## Ambiguities and choices
1. `C` : one constant for all occurrences (the statement asserts its existence, p. 12); every
   hypothesis is monotone in `C` so several constants would give the same statement.
   `C > 0` ("positive constant").
2. Deterministic vs randomized algorithm: deterministic (see above).
3. Truncation: round down (`floor`) to `d` digits, `d` one fixed number for all `i`, at least
   `log(C N/α)` (log = log₂, p. 12).  The number of digits is not given to the algorithm
   explicitly.
4. `k ≤ 3N/4`, `1 ≤ k`: real comparison.  "N ≥ C" and `q^{k/N} ≥ C√N`: real, as printed.
5. SIVP_γ norm: Euclidean (p. 12).  `γ` need not be rational/known to the algorithm
   ("given a rational upper bound for γ" concerns oracle-using algorithms, not here).
6. "except with probability `ε + 2^{-N/8}`" = failure probability `≤` that (not `<`).
7. `N` vectors `z_i ∈ ℤ^N` are indexed `z i c`; the LWE matrix is `A j i`, with `i` the sample
   index, `j < k` the coordinate: `a_i = (A j i)_j`, `Az = 0` is `∑_c A j c z_c ≡ 0`.
8. Polynomial `time : ℕ[X]` is evaluated at the length of the input list including the 2-bits-
   per-symbol blowup; equivalent to the paper's bit length up to a constant factor.
-/
