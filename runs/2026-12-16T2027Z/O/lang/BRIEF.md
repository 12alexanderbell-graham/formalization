# Blind reading brief: target O, family 383 (O167), Lang's geometric conjecture (OpenAI release, "Vojta's conjecture and strong Bombieri–Lang")

Committed before any reader runs (run 2026-12-16T2027Z). Readers A (Opus), B (Sonnet), C (Haiku), each alone.
Why this reading exists: the release's scope document 383 says "Lean proves Lang's geometric conjecture", but no
comparator challenge states it (index gate, O167). This brief reads the claim so it can be closed against the
outside library or shown open.

You have NOT seen, and must not look for, any Lean formalization of this claim (not in this repository, not in
OpenAI's release, not in `/home/claude/ext/oai`). Read only this brief and `sources/excerpts.tex` in this folder
(verbatim TeX of the abstract, the introduction's definition of the exceptional locus, and the theorem of the section
that proves it; its first line names the file, sha256 prefix and line ranges). No other file of this repository;
Mathlib's source at `/home/claude/pin/.lake/packages/mathlib` for names (Grep tool); no web.

**The claim to state** (abstract, second paragraph, first two sentences): *On a projective variety of general type over
an algebraically closed field of characteristic zero, the union of positive-dimensional subvarieties that fail to be
of general type is a proper closed subset.* The case D = ∅ only (no boundary, no ample H, no constant b).

**Two notions are fixed by the program as parameters, because Mathlib has no definition of them.** Do not define
them; take them as the first two explicit arguments of your theorem, with exactly these types:

```lean
(IsProj : ∀ {k : Type} [Field k] {X : AlgebraicGeometry.Scheme.{0}},
    (X ⟶ AlgebraicGeometry.Spec (CommRingCat.of k)) → Prop)      -- "X is projective over k (via this morphism)"
(GenType : ∀ {k : Type} [Field k] {Y : AlgebraicGeometry.Scheme.{0}},
    (Y ⟶ AlgebraicGeometry.Spec (CommRingCat.of k)) → Prop)      -- "Y (over k via this morphism) is of general type"
```

Everything else you write yourself from Mathlib and the source: what a variety over k is (which scheme-theoretic
conditions; the structure morphism to `Spec k`), algebraically closed and characteristic zero, what a subvariety of X
is (closed? integral? given as a closed immersion of a scheme, or as a closed irreducible subset? say which and why
the choice does not change the claim), its structure morphism to `Spec k` (the one you apply `GenType` to),
positive-dimensional (which dimension, of what), the union, "closed" (Zariski topology of X), and "proper" (proper
subset of what). Schemes in universe 0 (`Scheme.{0}`), fields in `Type`.

Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-16T2027Z/O/lang/<your letter>/reading.lean`, inside
`namespace ReaderL<your letter>` (`ReaderLA`, `ReaderLB`, `ReaderLC`), with every definition the claim needs written
by you, and the claim as `theorem reading_lang (IsProj …) (GenType …) : … := sorry`, as literally as possible.
Avoid junk values; say what each definition returns in degenerate cases (empty scheme, dimension 0, X itself as a
subvariety) and whether the source's claim includes or excludes them.

In a comment block below the code: every ambiguity and your choice. Check names and arities in Mathlib's source with
the Grep tool, not Bash grep.

Check the file compiles (it waits for a free slot; at most two elaborations run at once):
`PIN=/home/claude/pin bash /home/claude/formalization/scripts/external/writer_check.sh check /home/claude/scratch_lang <absolute path of your file>`
(`sorry` only in the claim theorem; "exit 0" at the end means it compiled). Reply with the file path, the theorem's
statement in one line, and one line per definition choice that could change the claim.
