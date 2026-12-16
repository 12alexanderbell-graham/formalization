# Blind reading brief, round 7: target O, introduction claims with no reading (rows O46 and O59) (OpenAI release, rev d8a83e95f)

Committed before any reader runs (run 2026-12-16T0827Z). Readers A (Opus), B (Sonnet), C (Haiku), each alone.

Why this round: the DONE audit of run 2026-12-16T0627Z found three introduction statements that no blind reader ever
read: Theorem `thm:sieve` of the Gaussian-moat paper (row O46) and the main theorems of the two companion
star-height papers (row O59, bounds four and thirteen). The coverage rule (EXTERNAL_CONCLUSIONS section 2, policy of
run 2026-12-16T0827Z) counts a claim as covered only when a blind reading of it is closed in Lean.

You have NOT seen, and must not look for, any Lean formalization of these claims: not in this repository, not in
OpenAI's release (`/home/claude/ext/` is off limits), not in any earlier reading of this repository (`runs/` other
than your own folder is off limits), not any existing Lean statement of these claims (no file whose name contains
`Moat`, `Gaussian` outside Mathlib, `Sieve` outside Mathlib, `StarHeight`, `Star_Height`, `Monoid` outside Mathlib).
Read only this brief and `sources/excerpts.tex` in this folder (verbatim excerpts; its first line names the files,
sha256 prefixes and line ranges). You may read Mathlib's source (`/home/claude/pin/.lake/packages/mathlib`, the
Mathlib of OpenAI's pin) for names of general notions (`GaussianInt`, `Zsqrtd.norm`, `Irreducible`, `Nat.Prime`,
`Finset`, `Function.Injective`, `Complex.abs` / `dist` on `ℂ`, `Language`, `Language.IsRegular`, `DFA`, `Fintype`,
`compl` on `Set (List α)`, `KStar`, …). No web.

Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-16T0827Z/O/cov7/<your letter>/reading.lean`, inside
`namespace ReaderCov7<your letter>` (`ReaderCov7A`, `ReaderCov7B`, `ReaderCov7C`), with every definition the claims
need written by you from the source and from the standard meaning of the words, and each claim as
`theorem … : … := sorry`, as literally as possible:

1. `reading_sieve`: Theorem `thm:sieve` (Finite sieve obstruction) of the Gaussian-moat paper, with the set
   𝒜(𝒫) as the excerpt defines it just before the theorem: for every real D ≥ 1 there is a finite set 𝒫_D of
   rational primes congruent to 1 modulo 4 such that 𝒜(𝒫_D) contains no infinite sequence of distinct points with
   successive distances at most D.
2. `reading_height_four`: Theorem `thm:main` of "Generalized Star Height at Most Four": for every finite alphabet Σ
   and every regular L ⊆ Σ*, h_Σ(L) ≤ 4.
3. `reading_height_thirteen`: Theorem `thm:main` of "Finite Monoid Computations and a Uniform Generalized Star-Height
   Bound": for every finite alphabet Σ and every regular L ⊆ Σ*, h_Σ(L) ≤ 13.

Definitions you must fix and justify:
- Claim 1: Gaussian integers and Gaussian primes (`GaussianInt`; "irreducible element"), the identification
  a+bi ↦ (a,b) and the distance |z − w| = √N(z − w); the choice of the conjugate prime factors π_p, π̄_p of norm p
  (the excerpt says the choice does not change 𝒜(𝒫): say whether your reading fixes one choice, quantifies over all
  choices, or lets the witness choose, and why that is what the theorem says); "z ≢ 0 mod π" (divisibility);
  "infinite sequence of distinct points" (a map ℕ → ℤ[i], injective, or an equivalent: say why); "successive
  distances at most D"; whether D ≥ 1 is a hypothesis. Say whether the set 𝒫_D may be empty (and why that is or is
  not a problem for the claim) and what "depends only on D" adds.
- Claims 2 and 3: generalized regular expressions (constructors 0, 1, letters, union, concatenation, complement,
  star), their languages (complement relative to Σ*), the height function exactly as displayed, h_Σ(L) as a minimum
  (say how you state "h_Σ(L) ≤ k": as the existence of an expression of height ≤ k denoting L, or through an
  explicit minimum; say why both are the same here, including what happens if no expression denotes L), "regular"
  (the finite-monoid excerpt says: accepted by a DFA with finite state set; the four paper says only "regular
  language": say whether your two readings use the same notion and why), "finite alphabet" (a `Fintype` type, or a
  `Finset`, or `Fin n`: say why the choice does not weaken the claim). The two papers each define these notions:
  you may share definitions between claims 2 and 3 only if the two excerpts define the same thing; say so in the
  comment block with the lines compared.

For each choice say whether it could make the claim easier than the source means and why it does not.

In a comment block below the code: every ambiguity and your choice, and anything the source leaves open. Check names
and arities in Mathlib's source.

Check the file compiles: `cd /home/claude/pin && export PATH=$HOME/.elan/bin:$PATH && flock /tmp/pinlean.lock lake env lean -DautoImplicit=false <absolute path of your file>`
(`sorry` only in the claim theorems; use a timeout of at least 15 minutes). Reply with the file path and one line per
theorem.
