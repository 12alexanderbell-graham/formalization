# Blind reading brief: target O, O114 "Random k-SAT: the limiting threshold for every k ≥ 3, the variance of the hitting time, and computability of the 3-SAT threshold" (OpenAI release)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone. You have NOT seen, and must
not look for, any Lean formalization of these claims. Read exactly these files and no others: this brief;
`ksat/sources/threshold.tex` (sha256 prefix 1ad5c5f6344eb352); `ksat/sources/variance.tex` (2810372d19ae9398);
`ksat/sources/computing.tex` (58248ab07cd99c83). All paths are under /home/claude/formalization/runs/2026-12-02T1628Z/O/.
Each excerpt's first line names the lines it copies. Do not list directories (no `ls`, no `find`), do not use
wildcards or globs in any path, do not open or print anything else in the repository (not even its configuration
files) or under /tmp or /home/claude/oai; no web. You may read Mathlib's source
(/home/claude/formalization/.lake/packages/mathlib) for names: search it with the Grep tool (a Bash `grep` may be
refused). \cite, \Cref, \eqref, \ref, \label, \ThresholdTheorem are references. Macros: \PP, \Prob are probability,
\EE, \E expectation, \Var variance, \sat the set of satisfiable formulas, \binom the binomial coefficient.

Write your file at exactly /home/claude/formalization/runs/2026-12-02T1628Z/O/ksat/<your letter>/reading.lean (create the
directory with `mkdir -p` of that exact path). One Lean 4 file, `import Mathlib` only, wrapped in
`namespace Reader<your letter>`, with every definition written by you from the source (Mathlib's notions may be used
where they say what the text says), and the claims as `theorem reading… : … := sorry`, as literally as possible:
- The model (all three papers use the same one; say if you think they differ): variables x_1, …, x_n (say how you
  index them, e.g. `Fin n`), literals, proper k-clauses (k distinct variables, each with a sign), CNF formulas as
  lists or sequences of clauses, satisfiability; the law of one random proper k-clause (uniform over the 2^k·C(n,k)
  proper clauses; say how you write it: a uniform measure on a finite type, `PMF.uniformOfFintype`, or an explicit
  count over the finite set of clause tuples), independent clauses C_1, C_2, … sampled with replacement, F_{n,m},
  P_n(m) = P(F_{n,m} satisfiable). You may define P_n(m) as an exact finite count (number of m-tuples of proper
  clauses whose conjunction is satisfiable divided by (2^k·C(n,k))^m): say whether you do and why it is the same law.
  The hitting time H_n = min{m ≥ 1 : F_m unsatisfiable} on the infinite clause sequence, its variance (say how you
  get a probability space for an infinite i.i.d. sequence, e.g. `MeasureTheory.Measure.pi`/`Measure.infinitePi`, or
  through the identity P(H_n > m) = P_n(m) and a formula for Var(H_n) from the tail probabilities; say which and
  why it is the same quantity), T_{n,B} = min{H_n, ⌊Bn⌋}, log, ⌊cn⌋.
- State as separate theorems: the threshold paper's Theorem (for every fixed k ≥ 3 there is α_k ∈ (0, ∞) with
  P_n(⌊cn⌋) → 1 for 0 ≤ c < α_k and → 0 for c > α_k; nothing at c = α_k) and its abstract's first sentence; the
  variance paper's Theorem (all four inequalities, every quantifier: k ≥ 3, ℓ_k, U_k, constants C_k, c_k > 0,
  "for all sufficiently large n", "for every fixed B > 0 there is C_{k,B}", the case B > U_k) and its abstract's
  sentences "for every fixed k ≥ 4, Var(H_n) = Θ_k(n)" and the k = 3 sentence; the computing paper's Theorem: its
  first sentence (the 3-SAT threshold α_3), and its second sentence (computability: one finite deterministic machine
  that on input r outputs a rational q_r with |q_r − α_3| ≤ 2^{-r}; say how you write "computable real" in Lean —
  e.g. `Computable` of a function ℕ → ℚ (Mathlib's `Computable` needs `Primcodable`), or `Nat.Partrec.Code` — and
  why it means what the text says), and the abstract's first sentence. You need not formalize the Chebyshev
  consequence or the window widths.
In a comment block below your code: every ambiguity and your choice. Avoid junk values (ℕ subtraction, x/0 = 0,
sSup/sInf/iSup/iInf of empty or unbounded sets, `Real.log` of non-positive numbers, limits that need not exist
(`limUnder`), `Nat.find`/`sInf` on ℕ of an empty set (it is 0), the variance of a non-integrable variable (Mathlib's
`variance` is 0 or junk then), C(n, k) = 0 when n < k (the law of a clause needs n ≥ k), ⌊·⌋ of negative numbers) and
say how. Write no decimals or fractions in a `/-! -/` module doc. Check the file compiles: `cd /home/claude/formalization
&& export PATH=$HOME/.elan/bin:$PATH && lake env lean <file>` (`sorry` only in the reading theorems; allow a few
minutes per compile). Reply with the path and a one-line summary; do not commit.
