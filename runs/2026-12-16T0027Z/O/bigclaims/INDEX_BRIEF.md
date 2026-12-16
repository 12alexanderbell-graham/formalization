# Index gate, families 382–385 (run 2026-12-16T0027Z; rule of `validation/EXTERNAL_O.md` "Index check")

An outside release's own index is a claim about its Lean. For each of OpenAI's families 382, 383, 384, 385
(github.com/openai/math at d8a83e95f, clone at /home/claude/ext/oai, read only):

1. Split the family's index paragraph in `/home/claude/ext/oai/CONTENTS.md` (anchor `family-38N`) into its separate
   headline claims (one line each, verbatim words).
2. For each claim, find whether a Lean statement states it: read the scope document `lean/docs/38N.md` (both the
   Scope prose and the "Comparator links" table) and the theorem statements of every Comparator challenge the table
   links (`lean/ComparatorChallenges/<Name>.lean`, the cited lines; read the definitions they use). Do not judge
   proofs; only whether some linked statement says the claim (same objects, same quantifiers, not weaker).
3. Classify each claim: **STATED** (name the challenge theorem, file:line), **DISCLOSED** (quote the scope sentence
   that says it is not formalized / not covered), or **UNDISCLOSED GAP** (neither: no linked statement says it and no
   sentence of the scope document excludes it). Also flag **WEAKER** where a linked statement exists but says less
   than the claim, quoting both. A claim the scope prose says "Lean proves" but which no Comparator challenge states
   is UNDISCLOSED GAP with a note "scope prose claims Lean, no comparator statement" (check `lean/OAI/` briefly by
   grep for a theorem that states it and name it if found).

Do not read any review, forum, blog or analysis of these papers. No web. No git. Write your table to
`/home/claude/formalization/runs/2026-12-16T0027Z/O/bigclaims/index/<letter>.md` and reply with the
UNDISCLOSED GAP and WEAKER lines only.
