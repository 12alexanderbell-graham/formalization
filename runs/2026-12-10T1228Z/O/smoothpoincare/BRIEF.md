# Blind reading brief: target O, family 381 "Exotic four-spheres and the smooth Poincaré conjecture" (OpenAI release update of 2026-12-04)

Committed before any reader runs (run 2026-12-10T1228Z). Readers A (Opus), B (Sonnet), C (Haiku), each alone.
You have NOT seen, and must not look for, any Lean formalization of this claim (not in this repository, not in
OpenAI's release, not Mathlib's `PoincareConjecture` file or any other existing Lean statement of the Poincaré
conjecture). Read only this brief and `sources/excerpts.tex` in this folder (verbatim: the family's index paragraph;
the opening section of "Exotic four-spheres detected by Khovanov homology" up to its theorem `X:headline`; the
abstract and the first 30 lines of the introduction of "The exact Yamabe invariant of an exotic four-sphere"; its first
line names the files, sha256 prefixes and line ranges). No other file of this repository except Mathlib's source
(`/home/claude/pin/.lake/packages/mathlib`, the Mathlib of OpenAI's pin) for names of general notions (manifolds,
spheres, homeomorphisms, homotopy equivalences, diffeomorphisms); do not open `Mathlib/Geometry/Manifold/PoincareConjecture.lean`;
no web.

This is smooth four-dimensional topology. The claim under test is the headline "The smooth four-dimensional Poincaré
conjecture is false", and the existence statement behind it. Write ONE Lean 4 file, `import Mathlib` only, at
`runs/2026-12-10T1228Z/O/smoothpoincare/<your letter>/reading.lean`, inside `namespace ReaderSP<your letter>`
(`ReaderSPA`, `ReaderSPB`, `ReaderSPC`), with every definition the claims need written by you from the source and
from the standard meaning of the words, and each claim as `theorem … : … := sorry`, as literally as possible:

1. `reading_spc4_false`: the negation of "the smooth four-dimensional Poincaré conjecture" as the source states the
   conjecture (X-head.tex, first paragraph). Write the conjecture as a `def` (a `Prop`) and the claim as its negation.
2. `reading_exotic`: there is a smooth four-manifold homeomorphic to S⁴ and not diffeomorphic to it (X:headline (2),
   "homeomorphic to S⁴ and is not diffeomorphic to it", for the sphere X_i itself; the Yamabe paper's "By Freedman's
   theorem X is homeomorphic to S⁴ … distinguishes the two smooth structures").
3. `reading_other_structure`: the topological four-sphere carries a smooth structure that is not diffeomorphic to the
   standard one (the Yamabe paper: "another smooth structure on the same topological manifold"). Say what "the same
   topological manifold" is in Lean (which type carries the new structure) and what "a smooth structure" is.

Definitions you must fix and justify: what S⁴ is (which type, which topology, which smooth structure is "standard");
what a smooth four-manifold is (charts, the model space, smoothness class C^∞ or analytic, boundary or not,
Hausdorff, second countable or paracompact, compactness for "closed", connectedness); "homotopy equivalent";
"homeomorphic"; "diffeomorphic" (smoothness class; orientation-preserving or not); in which universe the manifolds
live. For each, say whether your choice could make the claim easier than the source means (e.g. a smooth structure
that is not a C^∞ atlas, a diffeomorphism notion weaker or stronger than the standard one, a non-compact or
non-Hausdorff "manifold", a "sphere" that is not S⁴) and why it does not.

In a comment block below the code: every ambiguity and your choice, and anything the source leaves open. Check names
and arities in Mathlib's source.

Check the file compiles: `cd /home/claude/pin && export PATH=$HOME/.elan/bin:$PATH && flock <lockfile> lake env lean -DautoImplicit=false <absolute path of your file>`
(`<lockfile>` is given in your task message; `sorry` only in the claim theorems; use a timeout of at least 10
minutes). Reply with the file path, one line per theorem, and one line saying how S⁴, the smooth manifold and the
diffeomorphism are built.
