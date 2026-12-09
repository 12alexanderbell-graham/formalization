# Blind reading brief: target O, family "Laughlin spectral gap" (OpenAI release, "A Fock-space inequality and the Laughlin spectral gap", scope document 269)

Committed before any reader runs (run 2026-12-09T0428Z). Readers A (Opus), B (Sonnet), C (Haiku), each alone.
You have NOT seen, and must not look for, any Lean formalization of these claims (not in this repository, not in
OpenAI's release). Read only this brief and `sources/excerpts.tex` in this folder (verbatim TeX lines; its first line
names the files, sha256 prefixes and line ranges). No other file of this repository except Mathlib's source
(`/home/claude/formalization/.lake/packages/mathlib`) for names; no web.

This is physics: the fermionic Laughlin 1/3 state and Haldane's V₁ pseudopotential on the sphere and the plane.
Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-09T0428Z/O/laughlin/<your letter>/reading.lean`, inside
`namespace ReaderL<your letter>` (`ReaderLA`, `ReaderLB`, `ReaderLC`), with every definition the claims need written by
you from the source, and each claim below as `theorem reading_… : … := sorry`, as literally as possible:

1. Theorem `thm:fock`: for every 0 < γ < γ_*, a flux threshold Q_γ such that H_Q² ≥ γ H_Q on the whole Fock space
   F_Q for every Q ≥ Q_γ (operator inequality: H_Q² − γ H_Q positive semidefinite).
2. Corollary `thm:main`: N₀ ≥ 2 such that for N ≥ N₀ and Q = 3(N − 1), H_{N,Q} ≥ (1/25)(I − P_{L,N}) on ∧^N U_Q.
3. Corollary `cor:plane`: for every N ≥ 2, (H_N^pl)² ≥ γ_* H_N^pl on ∧^N 𝓑 (the planar, untruncated model). The
   Bargmann space is infinite-dimensional: you may state it on each homogeneous block (fixed N and total degree L), as
   the source's proof does, but then say in the comments whether that is equivalent to the statement on the whole space.

Definitions you must fix and justify from the source: U_Q (spin Q/2, its orthonormal basis and inner product), the
pair projector P^{(1)}_{ij} onto pair spin Q − 1, H_{N,Q} on antisymmetric states, the Fock space F_Q and H_Q,
γ_*, the Laughlin vector Ψ_{L,N} = ∏_{i<j}(u_i v_j − u_j v_i)³ as a vector of ∧^N U_Q and its projector, the Bargmann
basis e_j = z^j/√(j!), relative degree one and P^{(1)} on the plane. **Say explicitly how you define each projector**:
from its spin / degree definition (e.g. an eigenspace of a Casimir or the span of explicit vectors you derive), or by
taking the source's coefficient formula `lem:pair` / `v_p^pl` on trust. Both are allowed; the comment must say which,
because a formula taken on trust is a link that rests on the source's lemma, not on its definition.

In a comment block below the code: every ambiguity and your choice (inner products and normalizations, signs and
phases, the meaning of "≥" between operators, "sufficiently large", the domain of each inequality, whether N ranges
over all of 0..Q+1). Avoid junk values (ℕ subtraction where it can underflow, division by zero, `sSup`/`sInf` of
possibly empty or unbounded sets, `Nat.card`/`ncard` of infinite types). Check names and arities in Mathlib's source.

Check the file compiles: `cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH && lake env lean <file>`
(`sorry` only in the claim theorems; use a timeout of at least 10 minutes). Reply with the file path and one line per
theorem, and one line saying how each projector is defined.
