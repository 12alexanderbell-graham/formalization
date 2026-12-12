Verdict: weight-bearing

Referee of `reading.lean` (reader F) against Theorem C, paper p. 54 (excerpt p. 20), using only the excerpt PDF
(pp. 12-24 and 53-54). Line numbers count printed text lines from the top of the named block or page.

## Conventions used (source)

- p. 12, §1.1 ll. 4-6: "The letter C denotes a positive constant, which may be different at each occurrence, except
  within a statement that asserts the existence of such a constant C; it is absolute unless a dependence on parameters
  is stated." So all five C's in Theorem C are one constant, and it is absolute.
- p. 12, §1.1 l. 4: "We write log = log2 and ln = loge."
- p. 12, §1.1 ll. 19-20: "The bit length of a rational number, vector or matrix, or of a list of these, is the number
  of bits of its binary encoding."
- p. 12, §1.1 ll. 23-24: "An assertion holds except with probability p if it holds with probability at least 1 - p."
- p. 12, §1.1 l. 1: "||.|| is the Euclidean norm"; p. 12, lattice paragraph, l. 4: "lambda_i(X) for the successive minima".
- p. 14, after Def. 1.3, ll. 1-2: Lambda^perp(A) = {z in Z^m : Az = 0}; "A lattice that contains qZ^m ... is called a
  q-ary lattice".
- p. 14, SIVP bullet: "asks for n linearly independent vectors of L of norm at most gamma lambda_n(L)".
- p. 14 last line to p. 15 l. 1: nu_s "on a Euclidean space of dimension r has density s^{-r} rho_s",
  rho_s(x) = exp(-pi ||x||^2/s^2) (p. 14, §1.3 l. 1).
- p. 15, §1.4 l. 1: "The algorithms of our theorems use uniform random bits."
- p. 15, Lemma 1.8 ll. 2-3: algorithms "halt on every run within a number of steps that is polynomial in the bit
  length of their input"; p. 23, Thm 4.7 l. 4: "it runs in time polynomial in the bit length of its input".
- p. 19, Def. 3.1(a): m independent samples (a_i, b_i) in Z_q^k x R/Z, a_i uniform,
  b_i = <a_i, s>/q + e_i mod 1, e_i ~ nu_varsigma independent of a_i; "The numbers b_i in [0,1) are truncated to a
  fixed number of binary digits".
- p. 20, Def. 3.1(b) ll. 5-7: a solver "may read any number of binary digits of the numbers b_i; this number ... [is]
  given to the algorithm".

## Table

| Object | Verdict | Note |
|---|---|---|
| Constant C: one, absolute, positive, exists before the algorithm | MATCHES | `∃ C, 0 < C ∧ ∃ M p, ...`; single C per p. 12 ll. 4-6. |
| N ≥ C, 1 ≤ k ≤ 3N/4, q ≥ 2 integers | MATCHES | N ≥ 2 follows, so k/N is not a division by 0. |
| q^{k/N} ≥ C√N, log q ≤ 2^N | MATCHES | `rpow`, `Real.logb 2`. |
| α > 0, γ ≥ 1, ε ∈ (0,1) | MATCHES | γ real, not required rational (the text does not ask for rational). |
| 1/α ≥ Cγ√(N ln(N/ε)) q^{k/N} | MATCHES | ln = `Real.log`; argument N/ε > 2. |
| Satisfiability of hypotheses | MATCHES (satisfiable) | k = 1, q = 2^ℓ, α small, Z = f(A) a fixed exact SIVP solution: all hypotheses hold for every C. |
| LWE instance and its law | MATCHES | A uniform on Z_q^{k×N} (= iid uniform columns), e ~ ν_α^{⊗N} independent of A, stated on rectangles {A = A₀} × S, which determine the joint law since A is finite-valued. Density α^{-1}exp(-πx²/α²) is ν_α (p. 14-15). b_i = fract(<a_i,s>/q + e_i). |
| Arbitrary secret | MATCHES | s fixed and universally quantified before Ω; Z's law may depend on s. A random secret independent of (A, e) reduces to this by conditioning. |
| Truncation to ≥ log(CN/α) digits | MATCHES | t ∈ ℕ universally quantified with t ≥ log₂(CN/α); first t binary digits of b_i ∈ [0,1) (round down). t is visible to the algorithm, as in Def. 3.1(b). |
| SIVP_γ solution for Λ⊥(A) | MATCHES | N vectors of Λ⊥(A) ⊆ Z^N, linearly independent over ℝ, Euclidean norm ≤ γλ_N. `lambdaN` is the sInf of a set that is nonempty (q·e_j) and bounded below by 0, so it is not junk and equals λ_N. "For every ω" in place of "almost surely" makes no difference (modify on a null set). |
| Conditional independence of z from the errors given A | MATCHES | Elementary form P(A,Z,e∈S)P(A) = P(A,Z)P(A,e∈S) for discrete A, Z; P(A = A₀) = q^{-kN} > 0. Independence from the error vector jointly. Z may use extra randomness (Ω arbitrary). |
| What the algorithm is given | DIFFERS, minor (Underspecified; reading weaker) | The reading also gives q, k, N in a header. The text says "Given the instance and z_1, ..., z_N". The instance is one of LWE_{k,N,q,α}, and its Z_q entries cannot be interpreted, nor the output s ∈ Z_q^k written, without q. So giving the problem parameters is a reasonable reading of "the instance". The algorithm is not given α, γ, ε, C or s, which matches the text. |
| Output | MATCHES | Halting output = encoding of s (residues in [0,q)). |
| Classical polynomial time, machine model | MATCHES | `Machine` is a fixed finite object: finite stacks, finite alphabets on every stack (stricter than `FinTM2`), finite labels and states, and each `TM2.Stmt` a finite tree of maps between finite types. M and p are chosen after C and before all parameters. A uniform random-bit stack (p. 15 §1.4). |
| Measure of time and input size | MATCHES (small Underspecified edge) | Time ≤ p(\|w\|) on every input word and every coin string, worst-case as in Lemma 1.8 ("on every run"). \|w\| is a self-delimiting binary encoding of q, k, N, the a_i, the t digits of each b_i, and the z_j. It is within a polynomial of the paper's bit length (p. 12 ll. 19-20) in both directions: the header carries log q, and entries are encoded in binary. Edge case: if b_i is read as a rational, trailing zero digits drop out of the paper's bit length but are counted in \|w\| ≥ Nt. The reading's time allowance can then be larger, but only on inputs whose digit strings end in long zero runs, and it gives the algorithm no extra information. Negligible. |
| Failure probability and its space | MATCHES | Σ_w P(input word = w) · (fraction of coin strings on which M fails to output s within p(\|w\|)). This is the probability over the joint law of (A, e, Z) and independent uniform coins, with bound ε + 2^{-N/8} (p. 12 ll. 23-24). The events {word = w} are measurable: a countable union of {A=A₀}∩{Z=Z₀}∩{e ∈ Borel set}. Even if they were not, the outer measure only makes the claim harder. Written as a countable sum, so no lower integral of a non-measurable function enters. |

## Reasons, short

- No junk: sInf is over a nonempty set that is bounded below; logb, log and sqrt have positive arguments under the
  hypotheses; there are no ENNReal divisions by 0 or ⊤.
- Quantifier structure: ∃C ∃(finite machine, polynomial) ∀ parameters ∀ probability spaces. This is the paper's
  "there are an absolute constant C and a classical polynomial-time algorithm with the following property".
- The algorithm may be randomized. §1.4 allows this, and the failure probability covers the coins as well as "the
  instance and z_1..z_N". A deterministic algorithm (the paper's Babai rounding, p. 54) is a special case.
- The only departures from the text are giving q, k, N explicitly and the trailing-zero edge in bit length. Both are
  Underspecified in the text, neither makes the claim stronger than the source, and neither changes its substance.
  The reading bears the weight of Theorem C.
