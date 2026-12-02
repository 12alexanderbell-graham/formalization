# Blind reading brief: target O, O73 "Uniform sparsest cut: semidefinite gaps", O74 "Power savings for planar halving lines and k-sets", O75 "An infinite finitely presented periodic group / residually finite 2-group" (OpenAI release)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone, all three families.
You have NOT seen, and must not look for, any Lean formalization of these claims. Read exactly these files and
no others: this brief; `sparsecut/sources/excerpts.tex` (sha256 prefix 61d4991a8c3bcfc4); `halving/sources/excerpts.tex`
(8455b96ee0bed0de); `burnside/sources/excerpts.tex` (ec3e59080ffec174). All paths are under
/home/claude/formalization/runs/2026-12-02T0028Z/O/. Each excerpt's first line names the lines it copies. Do not
list directories (no `ls`), do not use wildcards or globs in any path, do not open anything else in the repository
or under /tmp or /home/claude/ext; no web. You may read Mathlib's source
(/home/claude/formalization/.lake/packages/mathlib) for names: search it with the Grep tool (a Bash `grep` may be
refused). \cite, \Cref, \eqref, \ref, \label are references.

Write each file at exactly /home/claude/formalization/runs/2026-12-02T0028Z/O/<family>/<your letter>/reading.lean,
where <family> is one of the three words `sparsecut`, `halving`, `burnside` (create the directory with `mkdir -p` of
that exact path). One Lean 4 file per family, `import Mathlib` only, wrapped in `namespace Reader<your letter>`, with
every definition written by you from the source (Mathlib's notions may be used where they say what the text says),
and the claims as `theorem reading… : … := sorry`, as literally as possible:
- O73 (sparsecut): OPT(C), negative-type semimetrics, GL(C) as the text defines them, and Theorem 1.1. If a minimum
  must exist to be written, write the claim so that it does not depend on a junk value, and say how.
- O74 (halving): halving pairs and h(P), Theorem 1.1; generic configurations, switches and S_k(P), Theorem 1.2
  (uniform bound over all ranks); and the Corollary (k-sets, and the level complexity), as literally as you can; if a
  notion has no usable Mathlib counterpart, define it yourself from the text, or state in the comment block exactly
  which part you could not write and why.
- O75 (burnside): from PAPER 1, the Steinberg group St_n(R) by the presentation in the text, J_n(R), Theorem 1.1 (both
  sentences) and the Corollary (property (T) and nonamenability: write what you can, say what you cannot); from
  PAPER 2, residual finiteness, 2-groups as the text defines them, and its Theorem 1.1, plus the abstract's sentence
  about Γ and G (Γ residually finite; G finite-index, infinite, finitely presented, residually finite, every element
  of 2-power order).
In a comment block below each file's code: every ambiguity and your choice. Avoid junk values (ℕ subtraction,
x/0 = 0, sSup/sInf/iSup/iInf of empty or unbounded sets, `Real.log` of non-positive numbers, `Real.rpow` of
negative bases, `deriv` of non-differentiable functions, integrals of non-integrable functions (`∫` is 0 then),
⊤/⊥ in extended quantities, `Nat.find`/`sInf` on ℕ of an empty set (it is 0)) and say how. Write no decimals or
fractions in a `/-! -/` module doc.
Check each file compiles: `cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH && lake env lean <file>`
(`sorry` only in the reading theorems; allow a few minutes per compile; compile one file at a time). Reply with the
three paths and a one-line summary each; do not commit.
