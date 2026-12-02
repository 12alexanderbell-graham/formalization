# Blind reading brief: target O, O100 "Koebe's circle-domain conjecture" (two papers), O101 "Markov type characterizes superreflexivity", O102 "Hilbert transforms along Lipschitz directions" (OpenAI release)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone, all three families.
You have NOT seen, and must not look for, any Lean formalization of these claims. Read exactly these files and
no others: this brief; `koebe/sources/excerpts.tex` (sha256 prefix db7813b1dba506ce); `markov/sources/excerpts.tex`
(a4e297c5d08f69ae); `liphilbert/sources/excerpts.tex` (f640303fcad85117). All paths are under
/home/claude/formalization/runs/2026-12-02T0828Z/O/. Each excerpt's first line names the lines it copies (the koebe
excerpt copies two papers). Do not list directories (no `ls`), do not use wildcards or globs in any path, do not
open anything else in the repository or under /tmp or /home/claude/ext; no web. You may read Mathlib's source
(/home/claude/formalization/.lake/packages/mathlib) for names: search it with the Grep tool (a Bash `grep` may be
refused). \cite, \Cref, \eqref, \ref, \label are references. `\Chat` is the Riemann sphere, `\E` expectation,
`\norm{x}` the norm, `\Lip` the Lipschitz constant, `\mathcal S` Schwartz functions.

Write each file at exactly /home/claude/formalization/runs/2026-12-02T0828Z/O/<family>/<your letter>/reading.lean,
where <family> is one of the three words `koebe`, `markov`, `liphilbert` (create the directory with `mkdir -p` of
that exact path). One Lean 4 file per family, `import Mathlib` only, wrapped in `namespace Reader<your letter>`,
with every definition written by you from the source (Mathlib's notions may be used where they say what the text
says), and the claims as `theorem reading… : … := sorry`, as literally as possible:
- O100 (koebe): the Riemann sphere (say which Mathlib type, e.g. `OnePoint ℂ`, and how you define conformal maps
  and Möbius transformations on it, including at ∞), domains, complementary components, circle domains (closed
  round disks or points; say what a "closed round disk" in the sphere is: disks, complements of open disks,
  closed half-planes with ∞), conformal equivalence, conformally removable compact sets, conformally rigid circle
  domains; first paper: Theorem 1.1 (every nonempty connected open G ⊆ Ĉ is conformally equivalent to a circle
  domain); second paper: Theorem 1.1, both sentences, each as a separate theorem.
- O101 (markov): finite stationary reversible Markov chains (say how you write the expectation E‖f(Z_t) − f(Z_0)‖^p
  as a finite sum with P^t), Markov type p with constant K (0 < K < ∞, every chain, every f, every integer t ≥ 1),
  equivalent norms, uniformly convex norms, superreflexive (as the excerpt defines it), uniformly smooth norms (say
  which standard definition you use: the excerpt does not define it), finitely representable spaces and reflexive
  spaces; Theorem 1.1 ("Markov type p for at least one p > 1 ⇒ superreflexive"); the characterization (nontrivial
  Markov type ⇔ superreflexive, "together with the known converse"); the answer to Naor's question (nontrivial
  Markov type ⇒ an equivalent uniformly smooth norm); and eq:superreflexive-characterization as used, each as a
  separate theorem. Say how you express "an equivalent norm" in Lean (a second norm structure on the same space,
  or a function `X → ℝ` with the norm axioms).
- O102 (liphilbert): Lipschitz unit vector fields v : ℝ² → S¹ and Lip(v), H^ε_{v,a} f (say how you avoid junk
  values of the integral when it does not converge), Schwartz functions on ℝ² (Mathlib's `SchwartzMap`), the L²
  norm, Theorem 1.1 (both displays: the uniform truncation bound with `a_*`, `C_*` absolute, and the principal-value
  L² and weak-(2,2) bounds, the latter with the principal value existing), and the scaled form for Lip(v) = L_v > 0
  at outer length a_*/L_v ("The theorem thus has the same constant at outer length a_*/L_v"), each as a separate
  theorem.
In a comment block below each file's code: every ambiguity and your choice. Avoid junk values (ℕ subtraction,
x/0 = 0, sSup/sInf/iSup/iInf of empty or unbounded sets, `Real.log` of non-positive numbers, `Real.rpow` of
negative bases, `deriv` of non-differentiable functions, integrals of non-integrable functions (`∫` is 0 then),
limits that need not exist (`limUnder`), ⊤/⊥ in extended quantities, `Nat.find`/`sInf` on ℕ of an empty set (it is
0), cardinalities of infinite sets (`Nat.card`, `Set.ncard` are 0 then)) and say how. Write no decimals or
fractions in a `/-! -/` module doc. Check each file compiles: `cd /home/claude/formalization && export
PATH=$HOME/.elan/bin:$PATH && lake env lean <file>` (`sorry` only in the reading theorems; allow a few minutes per
compile; compile one file at a time). Reply with the three paths and a one-line summary each; do not commit.
