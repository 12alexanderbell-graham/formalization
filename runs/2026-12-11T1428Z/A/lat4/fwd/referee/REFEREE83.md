# REFEREE83: hostile referee of reader A's Corollary 8.3 forward step (run 2026-12-11T1428Z)

Claim: `ReaderLat4A.reading_cor_8_3` follows from Anthropic's `QL.P04.End.moduli_turing` via `Fwd4.cor83_A`,
`Fwd4.fp_nat_of_ptc` / `fp_rat_of_ptc`, `Fwd4.anth_to_potm_gapq`; closure term `ClosureCor83A.lean`.

**Verdict: no defect found. The claim holds, with one residual risk (R1).**

## Evidence

Witness `fwd/Ref83X.lean`, compiled with `compileF.sh Fwd4.Ref83X`: exit 0, no errors. The `sorryAx` it reports
comes only from the stand-in below. The witness is not part of any closure and nothing should import it.

- `QL.P04.End.ref83_mt` is a stand-in whose signature is copied character for character from `Papers.lean:212`
  (6bb031d), with that file's namespace and opens (`open Common Real`, `open Euclid (...)`).
  - `example : Fwd4ModuliTuring := @ref83_mt` and the converse both check.
  - `Fwd4ModuliTuring = ∀ {c} c' {c₀} _ _, ∃ C n₀, TuringModuli … (C * n * Real.log n ^ ((3:ℝ)/2 + (1+c)/(c₀:ℝ)))`
    holds by `rfl`. So `log` is `Real.log` and the exponent uses real division.
- `ref83_closure : type_of% @ReaderLat4A.reading_cor_8_3`, built from the exact closure term of
  `ClosureCor83A.lean` (`fun c c' hc hc' c₀ hc₀ => Fwd4.cor83_A (@…) Fwd4.fp_nat_of_ptc Fwd4.fp_rat_of_ptc …`),
  elaborates. The interleaved implicit `{c}` / `{c₀}` cause no trouble: `@` turns off implicit insertion, and the
  argument is checked by defeq against the unfolded `Fwd4ModuliTuring`, where binder info does not matter. This is
  unlike the round-1 `exists_tests` defect (`RefClosureElab.lean`).
- An `example` proves by `rfl` that `type_of% @ReaderLat4A.reading_cor_8_3` equals reader A's statement, written out
  in full. Also, `lat-work/Readings/Lat4A.lean` is byte-identical to `runs/2026-12-11T0028Z/A/lat4/A/reading.lean`
  (diff).
- The compiled sources in `lat-work/Fwd4/` (Cor83, Cor83A, Ptc, PtcA–E, Compose4, Defs83, ClosureCheck2) are
  byte-identical to the run folder (cmp).
- Axioms in the logs are standard (`propext`, `Classical.choice`, `Quot.sound`) for `cor83_A`, `fp_triple`,
  `fp_nat_of_ptc`, `fp_rat_of_ptc` and `anth_to_potm_gapq`.
- A grep of Fwd4, Rev4, Machine4, Closure and Readings finds no `axiom`, `skipKernelTC`, `implemented_by`, `extern`,
  `native_decide` or `unsafe`. The only hits are tactic `macro`s, which are harmless.

## Checks

1. **Type copy and elaboration: OK** (see Evidence).
   - Competing `log` declarations exist only in other namespaces (`QL.Regev`, `QL.Reg09`, `QL.Interval.Ball`,
     `Cryptography.Process`). None is in `QL`, `QL.Common` or `QL.P04.End`, so the extra imports of `Papers.lean`
     cannot change how its statement resolves.
2. **cor83_A's statement is reader A's verbatim: OK.**
   - The `example … type_of%` line in `Cor83.lean` compiled, and `Ref83X` re-checks it by `rfl`.
   - The extra hypotheses `hmod`, `hN`, `hR` are discharged by real theorems in the closure, so they are not
     vacuous: `moduli_turing` is proved, `Ptc` is proved, and `ClosureCheck2` confirms the W4 types.
   - Reader A's `hc' : 0 ≤ c'` is unused, which is harmless.
3. **W4 (`PolyTimeComputable → FP unary`): no loophole possible.**
   - Its type is fixed: reader A's PTC in, Anthropic's `FP` out.
   - `QL.FP` is not trivial: `∃ V C, PolyTime V C ∧ ∀ i, Maps V C (x i) (f i)`, at `PaperDefs/Common/Programs.lean`.
   - Reading the all-`false`-coin path is legitimate, because `outputsWithin` requires the value on every path.
   - The `Enc` instances agree up to defeq; this is kernel-checked in `cor83_A`, which compiled
     (`hT … hfp` typechecks).
4. **Frozen-to-reader translation: faithful, and checked by the kernel at the reader's own definitions.**
   - `q := max q' 1` equals `q'` wherever reader A assumes `1 ≤ q'`.
   - `√β2 = β` follows from `β > 0`, which follows from `n^(-c) ≤ β`.
   - `dim c₀ n = (kOf c₀ n·n+3)n` comes from `Bridge4.largestExponent_A`.
   - Each `Admissible` field matches reader A's condition with the same strictness: `≤`, `≤`, `≤`, `≤`, `<`, `≤`.
   - The advantage goes through `Bridge4.lwe_A`, a proved theorem.
   - `Kof (ocomp O f)` obeys the frozen test's spec (`obeys83`).
   - `GapAnswered` together with `Bridge4.lambda1_A` (transposed basis) gives reader A's `correctProb` in both
     promise cases.
5. **Weaker than reader A? No.**
   - The final type is reader A's, by `rfl`.
   - `C` is chosen before `q', m', β`, as reader A requires.
   - `M'` is independent of `n` and `O`.
   - The bound "eventually in `n`" comes from `n ≥ max n₀ 1` together with `hev`.

## Risks

- **R1.** The closure module itself (`ClosureCor83A.lean`) has not been compiled anywhere: `QL.Consistency.Turing.Papers`
  is not built in `lat-work` or `zeta`, and only the replay will build it. `Ref83X` makes elaboration failure very
  unlikely, since it uses the same term and a stand-in with the identical signature. The replay is still the real check.
- **R2 (outside this step).** This step does not test whether reader A's own hypotheses can be satisfied (for example,
  whether some `POTM` meets `PolyTimeComputable` for a `q'` with `β q' ≥ 2√(n·n')`). If they cannot, the corollary is
  vacuous as reader A wrote it. That concerns the fidelity of the reading, not this derivation.
