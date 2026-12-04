# Blind reading brief: target O, O155 "The Unique Games Conjecture and optimal approximation thresholds" (OpenAI release; scope document 102; five papers)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone. You have NOT seen, and must not
look for, any Lean formalization of these claims. Read exactly these files and no others: this brief;
`ugames/sources/ugt.tex` (sha256 prefix 960a5c3842475c56); `ugames/sources/maxcut.tex` (93782116858a568d);
`ugames/sources/vertexcover.tex` (b8accfc01f7644cb); `ugames/sources/minuncut.tex` (9b12c6e280a6d9a8);
`ugames/sources/dfvs.tex` (b21880ef74d4e61d). All paths are under /home/claude/formalization/runs/2026-12-04T0628Z/O/.
Each excerpt's first line names the lines it copies. Do not list directories (no `ls`, no `find`), do not use wildcards
or globs in any path, do not open or print anything else in the repository (not even its configuration files) or under
/tmp or /home/claude/ext; no web. You may read Mathlib's source (/home/claude/formalization/.lake/packages/mathlib)
for names: search it with the Grep tool (a Bash `grep` may be refused). \cite, \Cref, \cref, \eqref, \ref, \label are
references. Macros: `\F` is the field with two elements (`\F_2^s` is 𝔽₂^s), `\val` the value of a game, `\GW` is
α_GW, `\eps` is ε, `\Val` the maximum cut weight of a graph whose edge weights sum to one, `\Uncut` uncut,
`\OPT` OPT, `\DFVS` the minimum directed feedback vertex set size, `\NP`, `\RP` the classes, `\abs{x}` is |x|,
`\N` the naturals.

Write one file at exactly /home/claude/formalization/runs/2026-12-04T0628Z/O/ugames/<your letter>/reading.lean (create
the directory with `mkdir -p` of that exact path). One Lean 4 file, `import Mathlib` only, wrapped in
`namespace Reader<your letter>`, with every definition written by you from the source (Mathlib's notions may be used
where they say what the text says), and the claims as `theorem reading… : … := sorry`, as literally as possible.
Name the theorems `reading_ugc`, `reading_maxcut_main`, `reading_maxcut_gap`, `reading_vc_gap`, `reading_vc_hardness`,
`reading_minuncut_main`, `reading_minuncut_2cnf`, `reading_dfvs_main` (add more only for clauses you decide to state
separately, and say why).

Computation model. Every claim is about deterministic polynomial-time reductions and NP-hardness. State them with
Mathlib's Turing machines: search Mathlib (`Mathlib/Computability/TuringMachine/Computable.lean` and nearby) for
`FinTM2`, `Turing.TM2ComputableInPolyTime`, `Turing.TM2OutputsInTime`, and read their definitions. Define every
encoding as a concrete function in your file; never take an encoding, a machine model or a language as a variable or
hypothesis of a reading theorem (a theorem quantified over an arbitrary encoding is false or vacuous). Say whether you
require every stack alphabet of the machine to be finite (Mathlib's `FinTM2` requires only the input alphabet to be a
`Fintype`; say why your choice matches "an algorithm"). A reduction "from 3SAT to instances X" is a polynomial-time
computable map from encoded formulas to encoded instances with the stated YES/NO implications; say whether the map is
on formulas (structured objects) or on all input words, and what it does on words that encode no formula if you choose
words. **3SAT**: define it yourself, completely: variables, literals, clauses (exactly three literals, or at most three:
say which the texts mean and why it does not change NP-hardness, but state what you choose), the formula as a list of
clauses, satisfiability by an assignment, and the binary encoding of a formula. Say why your 3SAT is the standard
NP-complete problem (do not prove it; but your definition must not make the problem easier: e.g. no restriction on the
number of occurrences of a variable unless the text says so, no promise beyond the text). "NP-hard to approximate
within α" and "would imply P = NP": define P and NP yourself in the same machine model (languages over `Bool`,
polynomial-time deciders and polynomial-time verifiers with polynomially bounded certificates), say why they are the
standard ones, and state what the text states (e.g. "if a deterministic polynomial-time algorithm always returns a
feasible solution within factor α, then 3SAT ∈ P", or "… then P = NP"; say which form each sentence of the text has
and state that one). "An NP-hard promise problem" (DFVS): state the claim the text makes; if you state it as "for every
language L in NP there is a polynomial-time reduction to (G, k) with the YES/NO alternatives", say why that is the
text's meaning. For a family indexed by a fixed parameter ("for every fixed ε, δ there are s and a reduction"; "for
every fixed m ≥ 4"; "for every fixed K ≥ 2"; "for every fixed real A ≥ 1") keep the quantifier order of the text, and
put the dependence of the polynomial on the parameter where the text puts it.

Objects, per paper (definitions are in the excerpts; write each yourself):
- `ugt.tex`: a Unique Games instance (finite vertex set, finite alphabet K, a nonempty list of oriented constraints
  (u, v, π) with π a permutation of K; repeated constraints: say whether the final instance may repeat them, given
  "simple"); labeling, satisfaction, value as a fraction of the list (real or rational division; nonempty list),
  val(G) as a maximum over labelings (say why it exists); explicit and unweighted; simple bipartite (two disjoint
  vertex sets, every constraint between opposite sides, at most one constraint per pair of opposite vertices: say
  whether orientation is from the left side, and how you count "at most one" with orientation); translations
  a(v) = a(u) + c over K = 𝔽₂^s. Theorem thm:ugc: for every fixed ε, δ ∈ (0, 1/2) there are s ≥ 1 and a deterministic
  polynomial-time reduction with the two implications, simple, bipartite, translation constraints, alphabet 𝔽₂^s;
  say how the output encodes the permutation tables or the translation offsets ("including the table of each
  permutation"). The sentence "Thus the result resolves the Unique Games Conjecture" is a claim too: state the
  conjecture as you read it from the excerpt (for every ε, δ there is an alphabet size for which the gap problem is
  NP-hard) only if the excerpt gives enough to state it; otherwise say so in the comment block.
- `maxcut.tex`: weighted graphs with rational weights, MaxCut, Val when weights sum to one; α_GW as the minimum in
  eq:gw-constant (say why the minimum exists; or define it by the formula on (0,1) of eq:gw-ratio and say why they
  agree; do not use `sInf` of a set you have not shown nonempty and bounded below without saying so); B(t). Theorem
  thm:main: for every fixed α with α_GW < α ≤ 1, NP-hard to approximate within α on simple unweighted graphs, in the
  meaning the text gives right after it ("a polynomial-time algorithm which always returns a cut of weight at least
  α times the maximum would imply P = NP"). Theorem thm:gap: fixed rational t ∈ (0,1), 0 < ε < (t − B(t))/4, graphs
  with a rational probability distribution on edges, NP-hard to distinguish YES Val ≥ (1+t)/2 − ε from NO
  Val ≤ (1 + B(t))/2 + ε: state it as a polynomial-time reduction from 3SAT with those implications (say why that is
  "NP-hard to distinguish") and say whether loops are allowed in these weighted graphs.
- `vertexcover.tex`: finite simple undirected graph, τ(G) the minimum vertex cover size; Theorem thm:gap (every fixed
  integer m ≥ 4, a deterministic polynomial-time reduction from 3SAT, strict inequalities with |V(G)|, explicit
  output); Corollary thm:hardness (every fixed real α with 1 ≤ α < 2: NP-hard to approximate within α; and the "thus,
  unless P = NP, no deterministic polynomial-time algorithm achieves 2 − ε for any fixed ε ∈ (0, 1]" sentence: state
  what an α-approximation algorithm is: it returns an actual cover of size at most α τ(G), on every input graph).
- `minuncut.tex`: Uncut_G(S), OPT_uncut (both parts may be empty); Theorem thm:main (every fixed integer K ≥ 2, a
  deterministic polynomial-time many-one reduction φ ↦ (G, k), k ≥ 1 binary, satisfiable ⇒ OPT ≤ k, unsatisfiable ⇒
  OPT > K k; graph size, work and bit complexity polynomial in the bit length of φ); the sentence "a deterministic
  polynomial-time C-approximation would imply P = NP" for every real C > 1; Corollary cor:min-2cnf-deletion (minimum
  2CNF clause deletion, explicit list of two-literal disjunctions, unit cost, OPT_del; NP-hard within every fixed real
  C > 1, and "would imply P = NP"). The NP ⊆ RP sentence is a remark: state it only if you can state it without new
  machinery; say what you chose.
- `dfvs.tex`: finite loopless digraphs (opposite arcs allowed), DFVS(G) as the minimum over F with G − F acyclic (say
  how acyclic is defined: no directed cycle; say why the minimum exists); Theorem thm:main (every fixed real A ≥ 1:
  a deterministic polynomial-time reduction from an NP-hard promise problem to instances (G, k), k a positive natural,
  YES DFVS(G) ≤ k, NO DFVS(G) > A k; "NP-hard to approximate within A"). The sentences after it (if and only if
  P = NP; feedback arc set; no opposite arcs) are not claims to state, except: if you state the "only if" direction
  ("an A-approximation in polynomial time implies P = NP"), state it as its own theorem.

In a comment block below the code: every ambiguity and your choice. Avoid junk values (ℕ subtraction, x/0 = 0,
sSup/sInf of empty or unbounded sets, `Finset.max'`/`Finset.min'`/`List.maximum` defaults, max or min over an empty
set, `Real.arccos`/`Real.arcsin` outside [−1, 1], cardinalities of infinite sets (`Nat.card`, `Set.ncard` are 0 then),
`Classical.choose` of an unproved existence) and say how. Write no decimals or fractions in a `/-! -/` module doc.
Check the file compiles: `cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH && lake env lean <file>`
(`sorry` only in the reading theorems; allow a few minutes per compile; compile one file at a time). Reply with the
path and a one-line summary per theorem; do not commit.
