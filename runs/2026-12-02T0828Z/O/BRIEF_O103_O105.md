# Blind reading brief: target O, O103 "Threshold repetition for entangled games", O104 "Lech's multiplicity conjecture", O105 "Hardness of coloring three-colorable graphs" (OpenAI release)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone, all three families.
You have NOT seen, and must not look for, any Lean formalization of these claims. Read exactly these files and
no others: this brief; `entangled/sources/excerpts.tex` (sha256 prefix e9f126b15433fbbe); `lech/sources/excerpts.tex`
(5ca00c5735f3ba11); `indepsets/sources/excerpts.tex` (001c3afd1a293d01). All paths are under
/home/claude/formalization/runs/2026-12-02T0828Z/O/. Each excerpt's first line names the lines it copies. Do not
list directories (no `ls`, no `find`), do not use wildcards or globs in any path, do not open or print anything else
in the repository (not even its configuration files) or under /tmp or /home/claude/ext; no web. You may read
Mathlib's source (/home/claude/formalization/.lake/packages/mathlib) for names: search it with the Grep tool (a Bash
`grep` may be refused). \cite, \Cref, \eqref, \ref, \label are references.

Write each file at exactly /home/claude/formalization/runs/2026-12-02T0828Z/O/<family>/<your letter>/reading.lean,
where <family> is one of the three words `entangled`, `lech`, `indepsets` (create the directory with `mkdir -p` of
that exact path). One Lean 4 file per family, `import Mathlib` only, wrapped in `namespace Reader<your letter>`,
with every definition written by you from the source (Mathlib's notions may be used where they say what the text
says), and the claims as `theorem reading… : … := sorry`, as literally as possible:
- O103 (entangled): finite two-player one-round games (question and answer sets, μ, V), finite-dimensional
  entangled strategies (finite-dimensional complex Hilbert spaces, unit vector ψ in the tensor product, POVMs; say
  how you write the tensor product and ⟨ψ, (M ⊗ N) ψ⟩ in Lean, e.g. with matrices), the success probability, the
  entangled value ω*(G) (say how you avoid junk values of the supremum), k-fold repetition with joint POVMs,
  W_k and Pr[W_k ≥ ⌈(v+δ)k⌉], Theorem 1.1 (eq:main) with its universal constant κ_0 and the exponent of δ exactly
  as printed, and its last sentence ("the same inequality holds for the supremum over those strategies"), each as a
  separate theorem; the abstract's sentences as far as they state something Theorem 1.1 does not.
- O104 (lech): Noetherian local rings, flat local homomorphisms, Hilbert–Samuel multiplicity e(A) (say how you avoid
  junk values of the limit, or state it as a predicate), Theorem 1.1 (Lech's conjecture); short complexes, χ_R,
  Frobenius scalar extension Φ^n, the Dutta multiplicity χ_∞ (as a limit: state it as a predicate or say how you
  avoid junk), and the Corollary (Dutta multiplicity over positive-characteristic complete domains), each as a
  separate theorem. Say what Mathlib lacks.
- O105 (indepsets): explicitly encoded Boolean 3-CNF formulas and their binary encoding length, satisfiability,
  nonempty finite simple graphs as an explicit output (adjacency matrix), three-colorability, α(G), deterministic
  polynomial-time algorithms (say exactly which model of computation you use: Mathlib's `Turing` machines,
  `Computability`, `Polytime` notions, or an explicit step-counting model, and how "running time and output size
  polynomial in the encoding length" is stated), Theorem 1.1 (for every fixed 0 < δ < 1/3), and the abstract's two
  consequences (NP-hardness of the distinguishing problem; NP-hardness of c-coloring three-colorable graphs for every
  fixed c ≥ 3), each as a separate theorem (say how you render NP-hardness).
In a comment block below each file's code: every ambiguity and your choice. Avoid junk values (ℕ subtraction,
x/0 = 0, sSup/sInf/iSup/iInf of empty or unbounded sets, `Real.log` of non-positive numbers, `Real.rpow` of
negative bases, limits that need not exist (`limUnder`), ⊤/⊥ in extended quantities, `Nat.find`/`sInf` on ℕ of an
empty set (it is 0), cardinalities of infinite sets (`Nat.card`, `Set.ncard` are 0 then)) and say how. Write no
decimals or fractions in a `/-! -/` module doc. Check each file compiles: `cd /home/claude/formalization && export
PATH=$HOME/.elan/bin:$PATH && lake env lean <file>` (`sorry` only in the reading theorems; allow a few minutes per
compile; compile one file at a time). Reply with the three paths and a one-line summary each; do not commit.
