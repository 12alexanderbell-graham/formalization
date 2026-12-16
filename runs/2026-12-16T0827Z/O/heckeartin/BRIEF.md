# Blind reading brief, round 8: target O, family 384, Corollary `r:divisors` (finite-order Hecke and Artin L-functions) (OpenAI release, rev d8a83e95f)

Committed before any reader runs (run 2026-12-16T0827Z). Readers A (Opus), B (Sonnet), C (Haiku), each alone.

You have NOT seen, and must not look for, any Lean formalization of these claims: not in this repository, not in
OpenAI's release (`/home/claude/ext/` is off limits), not in any earlier reading of this repository (`runs/` other
than your own folder is off limits), no file whose name contains `Hecke`, `Artin`, `RiemannHypothesis`, `ERH`
outside Mathlib. Read only this brief and `sources/excerpts.tex` in this folder (verbatim excerpts of the paper
"The extended Riemann hypothesis for Dedekind zeta functions": the introduction up to the corollary, and the proof
of the corollary; its first line names files, sha256 prefixes and line ranges). You may read Mathlib's source
(`/home/claude/pin/.lake/packages/mathlib`, the Mathlib of OpenAI's pin) for names of general notions (`NumberField`,
`IsDedekindDomain.HeightOneSpectrum`, `Ideal.absNorm`, `AdeleRing`, `RestrictedProduct`, `ContinuousMonoidHom`,
`IsGalois`, `Representation`, `Ideal.inertia`, `IsArithFrobAt`, `LinearMap.det`, `MeromorphicOn`,
`MeromorphicNFOn`, `meromorphicOrderAt`, `HasProd`, `AnalyticAt`, `DirichletCharacter`, …). No web.

Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-16T0827Z/O/heckeartin/<your letter>/reading.lean`,
inside `namespace ReaderHA<your letter>` (`ReaderHAA`, `ReaderHAB`, `ReaderHAC`), every definition written by you
from the source and the standard meaning of the words, each claim as `theorem … : … := sorry`, as literally as
possible:

1. `reading_hecke`: Corollary `r:divisors`, first half: over any number field, in the strip 0 < Re s < 1, all zeros
   of finite-order Hecke L-functions lie on Re s = 1/2.
2. `reading_artin`: Corollary `r:divisors`, second half: over any number field, in the strip 0 < Re s < 1, all zeros
   and poles of Artin L-functions lie on Re s = 1/2.

Definitions you must fix and justify (say for each whether it could make the claim easier than the source means):
- a finite-order Hecke character (idèle class character of finite order, or an equivalent: say which and why);
  which Euler factors its L-function has at ramified primes; whether you take primitive characters only, and what
  the proof's sentence "Omitting finitely many Euler factors can add zeros only on Re s = 0" tells you about which
  L-functions the claim covers;
- "the L-function" as a function on the strip: the Euler product converges only for Re s > 1; say how your reading
  refers to its meromorphic continuation (existence and uniqueness: does your statement assert existence of a
  continuation, assume one, or quantify over every function agreeing with the Euler product on Re s > 1?) and what
  "zero" and "pole" mean for it (order of a meromorphic function at a point, or values: say why);
- Artin L-functions: finite Galois extension, finite-dimensional complex representation of its Galois group,
  Euler factor det(1 − ρ(Frob) N𝔭^{−s} | V^{I}) on inertia invariants, which Frobenius (arithmetic or geometric),
  independence of the choice of prime above and of Frobenius; the base field ("over any number field");
- the strip and the line.
Keep every model assumption explicit as a hypothesis or a definition; nothing `opaque`, no `axiom`.

In a comment block below the code: every ambiguity and your choice, and anything the source leaves open. Check names
and arities in Mathlib's source.

Check the file compiles: `cd /home/claude/pin && export PATH=$HOME/.elan/bin:$PATH && flock /tmp/pinlean.lock lake env lean -DautoImplicit=false <absolute path of your file>`
(`sorry` only in the claim theorems; use a timeout of at least 15 minutes). Reply with the file path and one line per
theorem.
