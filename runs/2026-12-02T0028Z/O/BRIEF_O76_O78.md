# Blind reading brief: target O, O76 "A counterexample to Naimark's problem in ZFC", O77 "Strict hot spots on smooth simply connected planar domains", O78 "Counterexamples to the duality conjecture for metric entropy" (OpenAI release)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone, all three families.
You have NOT seen, and must not look for, any Lean formalization of these claims. Read exactly these files and
no others: this brief; `naimark/sources/excerpts.tex` (sha256 prefix ae877524674fc5c4); `hotspots/sources/excerpts.tex`
(e24cd31f90530324); `entropy/sources/excerpts.tex` (5436c3117f87b1fa). All paths are under
/home/claude/formalization/runs/2026-12-02T0028Z/O/. Each excerpt's first line names the lines it copies. Do not
list directories (no `ls`), do not use wildcards or globs in any path, do not open anything else in the repository
or under /tmp or /home/claude/ext; no web. You may read Mathlib's source
(/home/claude/formalization/.lake/packages/mathlib) for names: search it with the Grep tool (a Bash `grep` may be
refused). \cite, \Cref, \eqref, \ref, \label are references.

Write each file at exactly /home/claude/formalization/runs/2026-12-02T0028Z/O/<family>/<your letter>/reading.lean,
where <family> is one of the three words `naimark`, `hotspots`, `entropy` (create the directory with `mkdir -p` of
that exact path). One Lean 4 file per family, `import Mathlib` only, wrapped in `namespace Reader<your letter>`, with
every definition written by you from the source (Mathlib's notions may be used where they say what the text says),
and the claims as `theorem reading… : … := sorry`, as literally as possible:
- O76 (naimark): Theorem 1.1, both sentences, with the text's meanings of irreducible representation, unitary
  equivalence and faithful tracial state; say which Mathlib C*-algebra notions you use and why they say what the text
  says, or define them yourself.
- O77 (hotspots): μ as the text defines it (the infimum, eq. (1)), the real Neumann eigenspace V, and Theorem 1.1 (both
  displays) for every nonempty bounded simply connected open Ω ⊆ ℝ² with smooth boundary. If a notion (Sobolev space,
  weak Neumann eigenfunction, smooth boundary) has no usable Mathlib counterpart, define it yourself from the text and
  say how, or state in the comment block exactly which part you could not write and why.
- O78 (entropy): N(A,B), the polar, origin-symmetric convex bodies, and Theorem 1.1; also the conjectured inequality
  (eq. duality-conjecture) as a definition, and the sentence "the upper bound fails for every proposed pair of absolute
  constants" as a theorem. Avoid the junk value of `sInf` on an empty set of natural numbers, and say how.
In a comment block below each file's code: every ambiguity and your choice. Avoid junk values (ℕ subtraction,
x/0 = 0, sSup/sInf/iSup/iInf of empty or unbounded sets, `Real.log` of non-positive numbers, `Real.rpow` of
negative bases, `deriv` of non-differentiable functions, integrals of non-integrable functions (`∫` is 0 then),
⊤/⊥ in extended quantities, `Nat.find`/`sInf` on ℕ of an empty set (it is 0)) and say how. Write no decimals or
fractions in a `/-! -/` module doc.
Check each file compiles: `cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH && lake env lean <file>`
(`sorry` only in the reading theorems; allow a few minutes per compile; compile one file at a time). Reply with the
three paths and a one-line summary each; do not commit.
