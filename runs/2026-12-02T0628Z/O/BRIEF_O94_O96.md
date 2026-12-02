# Blind reading brief: target O, O94 "A power improvement in the Heilbronn triangle lower bound", O95 "Taming implies compatibility on four-manifolds", O96 "Elementary positivity of chromatic quasisymmetric functions" (OpenAI release)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone, all three families.
You have NOT seen, and must not look for, any Lean formalization of these claims. Read exactly these files and
no others: this brief; `heilbronn/sources/excerpts.tex` (sha256 prefix bd61db548e9c1e7f);
`taming/sources/excerpts.tex` (3e2a976b825ca0cb); `chromatic/sources/excerpts.tex` (c4a8eea90ddff696). All paths are
under /home/claude/formalization/runs/2026-12-02T0628Z/O/. Each excerpt's first line names the lines it copies. Do not
list directories (no `ls`), do not use wildcards or globs in any path, do not open anything else in the repository
or under /tmp or /home/claude/ext; no web. You may read Mathlib's source
(/home/claude/formalization/.lake/packages/mathlib) for names: search it with the Grep tool (a Bash `grep` may be
refused). \cite, \Cref, \eqref, \ref, \label are references.

Write each file at exactly /home/claude/formalization/runs/2026-12-02T0628Z/O/<family>/<your letter>/reading.lean,
where <family> is one of the three words `heilbronn`, `taming`, `chromatic` (create the directory with `mkdir -p` of
that exact path). One Lean 4 file per family, `import Mathlib` only, wrapped in `namespace Reader<your letter>`, with
every definition written by you from the source (Mathlib's notions may be used where they say what the text says),
and the claims as `theorem reading… : … := sorry`, as literally as possible:
- O94 (heilbronn): Area, Δ(P), Δ(n) (say how you avoid junk values of the minimum and the maximum), the almost n^{-2}
  formulation (eq. intro:almost), Theorem 1.1, and the "in particular" consequence that the almost n^{-2} formulation
  fails (for ε = η/2), each as a separate theorem.
- O95 (taming): a closed connected smooth real four-manifold (Mathlib's manifold notions), smooth almost complex
  structures, smooth real two-forms, symplectic, taming, compatible, Theorem 1.1, and Corollary 1.2 as far as the
  excerpt defines its terms (say what it does not pin down). Say exactly how you define smoothness and closedness
  of a two-form on a manifold.
- O96 (chromatic): natural unit interval graphs from h, proper colorings, χ_G(X;q) as a formal power series in
  countably many variables with coefficients in ℕ[q] (or ℤ[q]; say which), e_k and e_λ, D_G^0, ginv_G, Theorem 1.1
  (the existence of the procedure θ_G with the identity; say how you render "deterministic terminating procedure"),
  its "in particular" (elementary coefficients in ℕ[q]), and the path example (eq. main:path-example).
In a comment block below each file's code: every ambiguity and your choice. Avoid junk values (ℕ subtraction,
x/0 = 0, sSup/sInf/iSup/iInf of empty or unbounded sets, `Real.log` of non-positive numbers, `Real.rpow` of
negative bases, `deriv` of non-differentiable functions, integrals of non-integrable functions (`∫` is 0 then),
⊤/⊥ in extended quantities, `Nat.find`/`sInf` on ℕ of an empty set (it is 0), cardinalities of infinite sets
(`Nat.card`, `Set.ncard` are 0 then)) and say how. Write no decimals or fractions in a `/-! -/` module doc.
Check each file compiles: `cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH && lake env lean <file>`
(`sorry` only in the reading theorems; allow a few minutes per compile; compile one file at a time). Reply with the
three paths and a one-line summary each; do not commit.
