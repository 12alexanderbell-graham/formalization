# Referee report: reader A's Corollary 1.4 (a) via `Fwd4.cor14a_A` (run 2026-12-11T1428Z, lat4 fwd)

## Verdict

The mathematical chain holds. `Fwd4.cor14a_A`'s statement is exactly reader A's reading. Its four hypotheses are all true
statements, so none of them makes the result vacuous. The reader-A semantics are met with no junk-value loophole, and the
clock statement is the right one.

**The closure, though, does not compile as written: DEFECT D1.** The fix is one token. Until the closure has been fixed
and built by the replay, `reading_cor_1_4a` is closed only conditionally, on hypotheses that are true but not yet
discharged in Lean.

## Defects

**D1 (blocking, fixable). The `exists_tests` closure term does not elaborate.**

The term in question is `fun P told => P.exists_tests told`. It appears in `ClosureCor14aA.lean:21` and in
`ClosureCheck.lean:9`.

- The expected type is `∀ {ι} {α} [inst] (P) {u} {x} (_told : FP x u), …`.
- Lean inserts implicit lambdas only before the first explicit binder.
- So the binder `told` is matched against the implicit `{u : ι → ℕ}`, and the application `P.exists_tests told` fails.

The failure does not depend on whether the copied type is exact. Witness: `referee/RefClosureElab.lean`. It was compiled
with plain `lean` against `Fwd4.FwdDefs` from lat-work, and its output was written to the scratchpad, not to lat-work.

- `fun P => h P` passes.
- `fun P told => h P told` fails with `argument told has type ι✝ → ℕ but is expected to have type QL.FP ?m ?m`.

The same failure was reproduced in a Mathlib-free toy.

- **Fix:** `(fun P => P.exists_tests)` or `@QL.Common.PolyOracleProgram.exists_tests`.
- **Why the authors missed it:** neither closure module was ever compiled. Anthropic's `QL.Consistency.Turing.Oracle`,
  `QL.Close.Short.FP` and `QL.Papers.P04` are not built in `/home/claude/zeta/lattices`, and run 1228Z's
  `Rev4.RevFinal` (plus `RevAssembly`, `StrFP` and `Sim*`) is not present in `/home/claude/lat-work/Rev4`.

## Checks

**(1) `QL.Fwd4ExistsTests` against `exists_tests`: OK (textual check; the replay must confirm it).**

Same body, binder for binder:

- The section variables `{ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]` reduce to `{ι} {α} [∀ i, Enc (α i)]`.
  `β` and its instance are dropped because they are unused in the statement.
- The binders `{u} {x}` and `told` come in the same order.

There are two cosmetic differences. FwdDefs leaves out `open ProgramTable`, and it imports fewer modules. Every free
identifier (`FP`, `bitSize`, `bitsOf`, `RandomFunction`, `PolyOracleProgram`, `OracleTuring`, `Enc`) has a unique
declaration in `PaperDefs/Common`, so the extra open cannot change name resolution. No concrete instance is resolved in
the statement.

Nothing was weakened or strengthened. This becomes kernel-checked only once D1 is fixed and the closure is built.

**(2) Hypotheses of `cor14a_A`: OK.** None is unsatisfiable. Each is a proved theorem:

- `hcor` is `QL.P04.corollary_1_4a` (`proof/QL/Papers/P04.lean:302`, namespace `QL.P04`, public).
- `hex` is discussed under (1) and D1.
- `hfp` is `(QL.Poly.const 0).fp`. This is the same term Anthropic uses in `moduli_turing` (`Papers.lean:218`), and
  `Poly.fp` is public in `QL.Close.Short.FP`. It has not been compiled here.
- `hppt` is `Rev4.advA_ppt_const k`. Its type is `AdvPPT k` after unfolding the definition. Run 1228Z's referee found no
  defect in it, but it is not built in the current lat-work.

The statement in `Cor14aA.lean` is character-for-character reader A's. The `example … : type_of% (reading_cor_1_4a c hc k hk)`
line compiled (`Cor14aA.olean`, standard axioms). `Readings/Lat4A.lean` is byte-identical to `reading.lean`. Reader A's
hypothesis `Set.Infinite` goes unused, which only makes the proved result stronger.

The quantifier order is right: `C` is chosen from `hcor c hc k hk` before the adversary, and `M'` is fixed before `n`.

**(3) Semantics: OK, no junk-value loophole.**

- `anth_to_potm_gap` proves that `outProb M' O (gapInput B d) true` equals the `toReal` of Anthropic's law at
  `some (bitsOf true)`, and that the law at `false` is at most `outProb … false`. Both lower bounds of 2/3 are therefore
  transferred in the right direction.
- `correctProb` is unfolded by `split_ifs` on `lambda1 B ≤ d`.
- The promise in the else-branch is used correctly: `hle` is false, so `C·…·d < λ₁`, and the expression is rearranged with
  `ring`.
- The real supremum in `outProb` cannot produce a junk 0: the step from the reader's `outProb` to the law is a proved
  equality chain (`h5`, `h4`, `h3`, `h2`, `hO`), ending in the `toReal` of a PMF value, which is at most 1.
- `noOracle` is passed through `Kof noOracle`, which is short (`kof_short`). Anthropic's class over `Empty` constrains
  nothing.
- Transposition is handled throughout: `HasIndependentColumns (Bᵀ)` comes from `LinearIndependent ℚ B`, and
  `Bridge4.lambda1_A` gives `λ₁` (compiled).
- `PolyTime` holds on every string, through `(h4 x).1` and `ntm_to_potm`.

**(4) Clock: OK.** The type of `ntm_clock` matches the stub `ClockIface` verbatim:

- the clocked machine halts within `b (|x|+1)^e` steps on every `x`, with no premise;
- its `outProb` equals `M`'s for every `O` and every `out` whenever `M.haltsWithin x (A (|x|+1)^D)`.

In `Compose3`, that premise is discharged with the bound `bound t ≤ A t^D`. This is derived from Anthropic's `TuringHalts`
at `τ = (bitSize y + 2)^e`, from `|g x| ≤ cg·t^(dg+1)`, and from the bounds of stages 0428Z. The premise is therefore
needed, and supplied, only on well-formed instances, which is exactly where it is used.

**(5) Hygiene: OK.** The fwd sources match their lat-work copies byte for byte. No compiled module imports an `*Iface`
stub. There is no `sorry`, `axiom`, `native_decide` or `implemented_by` outside the stubs, and no `Machine4`, `Fwd4`,
`Rev4` or `Closure` log reports a `sorry` or a non-standard axiom.

## Risks (not defects)

- **R1.** The closure depends on four modules that have not been compiled in this environment: Anthropic's
  `QL.Consistency.Turing.Oracle`, `QL.Close.Short.FP` and `QL.Papers.P04`, and run 1228Z's `Rev4.RevFinal` chain. The
  axioms of Anthropic's `exists_tests` and `corollary_1_4a` are also unchecked here. The replay has to run
  `#print axioms A5Lat4ACor14a.closure_A_cor_1_4a`.
- **R2.** The match in (1) was checked only by reading the text, because the `Oracle` olean is missing. After D1 is fixed,
  the closure line itself is the decisive check.
