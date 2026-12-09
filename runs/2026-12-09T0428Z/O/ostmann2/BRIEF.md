# Blind reading brief: target O, family O5 second challenge (OpenAI release, "The additive indecomposability of the primes")

Committed before any reader runs (run 2026-12-09T0428Z). Readers A (Opus), B (Sonnet), C (Haiku), each alone.
You have NOT seen, and must not look for, any Lean formalization of these claims (not in this repository, not in
OpenAI's). Read only this brief and `sources/excerpts.tex` in this folder (verbatim TeX lines; its first line names
the files, sha256 prefixes and line ranges). No other file of this repository except Mathlib's source
(`/home/claude/formalization/.lake/packages/mathlib`) for names; no web.

Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-09T0428Z/O/ostmann2/<your letter>/reading.lean`,
inside `namespace Reader<your letter>2` (`ReaderA2`, `ReaderB2`, `ReaderC2`), with every definition the claims need
written by you from the source (the source's ℕ₀, its "positive primes", its A + B, "asymptotically equal",
symmetric difference), and each claim below as `theorem reading_… : … := sorry`, as literally as possible:

1. Theorem "Two infinite summands" (label `thm:main`, 02-preliminaries.tex).
2. Lemma "Finite summands" (label `lem:finite-factor`): its statement only.
3. The introduction's sentence "In particular, if |A|,|B| ≥ 2 and A+B contains every sufficiently large prime, then it
   contains infinitely many composite numbers." (01-introduction.tex). Use the source's meaning of "composite".

In a comment block below the code: every ambiguity and your choice (what "infinite", "finite", "sufficiently large",
"composite", "agrees with 𝒫 outside a finite set" become, and why). Avoid junk values (ℕ subtraction, `Set.ncard` or
`Nat.card` of possibly infinite sets, `sSup`/`sInf` of possibly empty or unbounded sets). Be careful with Mathlib
names whose arity or meaning you have not checked in Mathlib's source.

Check the file compiles: `cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH && lake env lean <file>`
(`sorry` only in the claim theorems). Reply with the file path and one line per theorem.
