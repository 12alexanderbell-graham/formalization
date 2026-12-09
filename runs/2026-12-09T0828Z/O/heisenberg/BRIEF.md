# Blind reading brief: target O, family "Heisenberg ferromagnet" (OpenAI release, "Spontaneous magnetization in the quantum Heisenberg ferromagnet", scope document 271)

Committed before any reader runs (run 2026-12-09T0828Z). Readers A (Opus), B (Sonnet), C (Haiku), each alone.
You have NOT seen, and must not look for, any Lean formalization of this claim (not in this repository, not in
OpenAI's release). Read only this brief and `sources/excerpts.tex` in this folder (verbatim TeX lines of the paper's
introduction, 1-78; its first line names the file, sha256 prefix and line range). No other file of this repository
except Mathlib's source (`/home/claude/formalization/.lake/packages/mathlib`) for names; no web.

This is physics: the nearest-neighbour isotropic quantum Heisenberg ferromagnet on Z^d, its infinite-volume
quasi-local C*-algebra, the Heisenberg dynamics, KMS states. Write ONE Lean 4 file, `import Mathlib` only, at
`runs/2026-12-09T0828Z/O/heisenberg/<your letter>/reading.lean`, inside `namespace ReaderH<your letter>`
(`ReaderHA`, `ReaderHB`, `ReaderHC`), with every definition the claim needs written by you from the source, and the
claim as `theorem reading_main : … := sorry`, as literally as possible:

1. Theorem `thm:main`: for every integer d ≥ 3 and every spin S ∈ {1/2, 1, 3/2, …} there is a finite β₀(d,S) > 0
   such that for every finite β ≥ β₀ the dynamics of the Hamiltonian (eq:hamiltonian) has a translation-invariant
   β-KMS state ω with ω(S_0^z) ≥ S/4.

If the source's setup asserts a fact your statement needs (for instance that the dynamics τ_t exists as the norm
limit along increasing boxes), decide whether it belongs in the claim, as a hypothesis, or as a separate
`theorem reading_dynamics : … := sorry`, and say why in the comments. Do not assume what the theorem asserts.

Definitions you must fix and justify from the source: the one-site space C^{2S+1}, its basis (e_m), S^z, S^±, S^x,
S^y; the finite-volume Hamiltonian H_Λ (each unordered nearest-neighbour edge once, coupling one, the sign); the
quasi-local algebra 𝒜 (norm completion of the union of the local algebras 𝒜_F = ⊗_{x∈F} M_{2S+1}(C)); local
observables and S_0^z as an element of 𝒜; the dynamics τ_t (norm limit of e^{itH_Λ} A e^{-itH_Λ} along increasing
boxes); states (positive, normalized linear functionals); the β-KMS condition exactly as (eq:kms-definition) states
it; translations T_x and translation invariance. **Mathlib has no infinite tensor product of C*-algebras: you must
construct 𝒜 yourself.** Any construction is allowed (for instance operators on a Hilbert space that carries the
local algebras, or an abstract C*-algebra with stated properties), but say in the comments exactly what you built and
why it is the source's 𝒜 (what makes it the norm completion of the union of the 𝒜_F with the usual embeddings), and
whether your claim would change if 𝒜 were realized differently. Never take the algebra, the dynamics, a state space
or a Hilbert space as a variable or hypothesis of `reading_main` unless the source does.

In a comment block below the code: every ambiguity and your choice (spin labels and normalizations, the edge set and
whether edges are counted once, the sign of H, the KMS convention and which of the two orders A·τ_t(B) and τ_t(B)·A
sits at Im z = β, boundedness/continuity/analyticity of F, "sufficiently low temperature", the range of S, how
S/4 is compared with ω(S_0^z) when ω is complex-valued). Avoid junk values (ℕ subtraction where it can underflow,
division by zero, `sSup`/`sInf` of possibly empty or unbounded sets, limits that may not exist: say what your
`lim`/`limUnder` returns when the limit does not exist). Parenthesize every integral, `∫⁻`, `⨆` or `⨅` that is
followed by `+` or `-` terms: their body extends to the right past `+` and `-`. Check names and arities in Mathlib's
source.

Check the file compiles: `cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH && lake env lean <file>`
(`sorry` only in the claim theorems; use a timeout of at least 10 minutes). Reply with the file path, one line per
theorem, and one line saying how 𝒜 and τ are built.
