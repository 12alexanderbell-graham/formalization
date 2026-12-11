# Writer brief (run 2026-12-11T0828Z, A5 paper 4: reader B's machine)

Goal of the whole chain: from Anthropic's kernel-checked `QL.P04.End.main_turing` / `easy_turing` (theorems about a
`QL.OracleTuring k Q`) to blind reader B's readings `ReaderLat4B.reading_thm_1_2` / `reading_thm_1_3` (about reader
B's `ReaderLat4B.OracleTM`). Run 2026-12-11T0428Z did the same for reader A; its chain (Anthropic → `ZTM` → `NTM` →
reader A's `POTM`) is proved and compiled. For reader B we reuse its first stages (`stageA'`, `ztm_query'`,
`ztm_input'`, `ztm_to_ntm`, all generic) and add four pieces plus the glue. The interfaces are frozen in
`BIface.lean` / `BThmIface.lean` (definitions in `BDefs.lean`), and their composition is already checked in
`BCompose.lean` (from the stubs).

## Common to every writer
- Directory: `/home/claude/formalization/runs/2026-12-11T0828Z/A/lat4/machineB/` (call it `$D`). Your files:
  `$D/<Name>.lean`, module name `Machine4.<Name>` (you may split into several modules `Machine4.<Name>…`).
  Do not edit any other file.
- Environment: Anthropic's pin (Lean 4.34.1, Mathlib d13f23b). Compiled modules live in `/home/claude/lat-work`
  (`Readings.Lat4A`, `Readings.Lat4B`, `Machine4.Model`, `Machine4.BDefs`, `Machine4.DefsC`, `Machine4.BIface`,
  Anthropic's `QLStatement.*`/`PaperDefs.*` through `/home/claude/outside/z23/lattices/.lake/build`, and, as they finish
  compiling, run 0428Z's chain `Machine4.Fold`, `Machine4.StageA*`, `Machine4.Query*`, `Machine4.Input*`, then
  `Machine4.BCompose` and `Closure.Bridge4*`). An `.olean` in `/home/claude/lat-work/<path>` means the module is ready.
- Compile one module: `$D/compileB.sh Machine4.<Name> $D/<Name>.lean` (absolute path). It prints errors and
  non-standard axioms. At most two compiles run at once on this machine (it waits for a slot); 2 cores and 7 GB are
  shared by five writers: compile one module at a time, no `lake build`, keep files small enough to compile in a few
  minutes (split into several modules when a file grows past ~400 lines).
- Read-only sources: reader B `/home/claude/formalization/runs/2026-12-11T0028Z/A/lat4/B/reading.lean`; reader A
  `/home/claude/formalization/runs/2026-12-11T0028Z/A/lat4/A/reading.lean`; the models
  `/home/claude/formalization/runs/2026-12-11T0428Z/A/lat4/machine/Model.lean` (`NTM`, `ZTM`, `rd`, `wr`) and
  `$D/BDefs.lean` (`bEnc`, `decB`, `oA`, `BTM`); run 0428Z's proved chain in
  `/home/claude/formalization/runs/2026-12-11T0428Z/A/lat4/machine/` (its brief `WRITERS.md` there explains each piece;
  copy and adapt its constructions and lemmas freely); Anthropic's sources under `/home/claude/outside/z23/lattices/`.
- Statement: copy yours verbatim from `BIface.lean` (or `BThmIface.lean`) into your module, name it with a prime
  (`ntm_to_btm'`, …), same namespace `Machine4`, and end the file with
  `example : <the stub's type> := <your primed theorem>`-style check if convenient, and `#print axioms <theorem>`.
- No `sorry`, `axiom`, `native_decide`, `implemented_by`, `extern`, no new `instance` that changes a reader's or
  Anthropic's definitions. Helper definitions and lemmas are free.
- If your statement is false, stop and reply with the counterexample (a Lean proof of its negation if you can).
- Work in stages and keep a compiling file: construction first (with `#eval`/`decide` tests on a tiny machine where
  possible), then the step lemmas, then the run lemma, then the time bound. If time runs short, return the best
  compiling file with the remaining gaps as explicitly named `sorry` lemmas and say exactly which remain.
- Reply: the module names (in import order), the final compile line (`exit 0 …, non-standard: 0`), the `#print axioms`
  line of your main theorem, the time you spent, and anything a later reader must know (design choices, surprises).

## Writer N: `ntm_to_btm` (file `NtmBtm*.lean`)
From an `NTM Γ` (reader A's input tape on the bit string `x`, reader A's query tape over `Option Bool`, `K` one-way work
tapes; `haltProb`/`outProb`/`haltsWithin`) run on `x = bEnc w` to a `BTM Γ'` run on reader B's word `w` (blank-free).
Points that carry the proof:
1. Input. Suggested: first copy `w` onto an extra one-way work tape as the bits of `bEnc w` (3 bits per symbol, `some`
   cells), reading reader B's input tape left to right until the first blank (blank-free `w`, so that is cell |w|),
   then return that head to cell 0 (you need a way to know where cell 0 is: a one-way tape's left move at 0 stays, so
   mark cell 0 or keep the head count implicit in the copy). Then the NTM's input reads `x[h]?` are this tape's
   `rd t h` (blank beyond the list, left move at 0 stays: exactly reader A's semantics). Alternatives are fine.
2. Query tape. The NTM's query tape (`List Sym_A`, `readT`/`writeT`, `Move.apply`) behaves exactly as a one-way work
   tape (`rd`/`wr`); keep it on an extra work tape. When the NTM is in a `query` state, run a macro: write
   `decB (tapeContent qry)` onto reader B's query tape from cell 0 (it is blank with head 0 at that moment: keep this
   as an invariant; `decB` never produces a blank, so `ReaderLat4B.wordFrom` of the result is exactly that word), then
   `ask`; reader B's semantics then blank the query tape and reset its head, restoring the invariant. The macro needs to
   return the query-copy tape's head to the NTM's query head position (mark it, e.g. alphabet `Option Bool × Bool`,
   and mark cell 0). Its cost is O(length of the used part of that tape) = O(N) per query, so O(N²) in all.
3. Probabilities: deterministic macro steps do not change `pOut`; `flip` gives `(p true + p false)/2` vs the NTM's
   `1/2 * p false + 1/2 * p true`; `ask u` with `u = decB (tapeContent qry)` gives `O u * … + (1 - O u) * …` and
   `(oA O).prob s = O.acc (decB s)`. The NTM's `outProb` is `⨆ N, haltProb …`: once all branches halt within `N`,
   `haltProb` is constant from `N` on (run 0428Z's `OneTape*.lean` may already have monotonicity lemmas for `NTM`;
   search them).
4. Time: `a * (N + |w| + 1)^2` and every `T` above it (prove `haltsBy`/`pOut` stable in the fuel once halted).

## Writer O: `btm_to_otm` (file `BtmOtm*.lean`)
`K` one-way work tapes over `Option Γ` onto reader B's ONE two-way work tape over `ReaderLat4B.Sym` (5 symbols:
`zero one sep neg blank`), quadratic time; reader B's input tape, query tape, `flip`, `ask`, `halt` passed through
(the input and query tapes are identical in `BTM` and `OracleTM`). Adapt run 0428Z's `ntm_to_potm` (files
`OneTape.lean`, `OneTapeA`–`E`: one-hot alphabet reduction, super-cells of `3K+1` cells, sweeps): the target tape is
now two-way (use cells `≥ 0`, or a left-end mark), over `Sym` instead of `Option Bool`, and each `BAct.step` writes
one query symbol and moves the input and query heads: do those at the end of the simulated step and hold the input and
query tapes still during the sweeps (rewrite the scanned query symbol, move `stay`). Prove for every `T ≥ a (N+1)^2`:
`RunsWithin M' w T` and `pAcc M' w O T out = M.pOut w O out N M.initCfg` for every real-valued `O` (no probability
facts needed: the trees agree up to deterministic steps).

## Writer QB: `queryXdB` (file `QueryXdB*.lean`)
A deterministic stack machine (`Spec`, `Spec.Computes` in run 0428Z's `DefsC.lean`) computing `f` with
`f (QL.bitsOf S) = bEnc (ReaderLat4B.encSamples m n' (fun i j => (S.1 i j).val) (fun i => (S.2 i).val))` for every
`n' m q`, `[NeZero q]`, `S : QL.Common.Samples (ZMod q) (ZMod q) m n'`, and halting in polynomial time on EVERY bit
string. Adapt run 0428Z's writer F (`QueryXd.lean`, `QueryXdEnc.lean`, `QueryXdM.lean`, `QueryXdRun.lean`,
`QueryXdRuns.lean`: same input `bitsOf S`, reader A's output encoding). Reader B's `encNatS` is binary most significant
bit first (`0` is `[zero]`), then `sep`; each output symbol is emitted as its 3 bits `cB`.

## Writer IB: `inputXdB` (file `InputXdB*.lean`)
A stack machine computing `g` with `g (bEnc (ReaderLat4B.encGap [n, k, m, p, q] [a2, d0] B)) =
QL.bitsOf (((n, q, k, m, p, a2) : ℕ × ℕ × ℕ × ℕ × ℕ × ℚ), (B : QL.RatMatrix n n), d0)` for all `n q k m p a2 B d0`,
halting in polynomial time on EVERY bit string. Adapt run 0428Z's writer G (`InputXd.lean`, `InputXdA`–`F`; it did
reader A's encoding with a transpose). Here: reader B's header order is `n, k, m, p, q` (Anthropic's `n, q, k, m, p`);
reader B's rationals are `encInt num ++ [sep] ++ encNatS den` with `encInt` an optional `neg` then `encNat |num|`;
reader B's matrix is written row by row (`B i j`, `i` outer) and is Anthropic's matrix itself (no transpose); find
the order in which `QL.bitsOf` writes a `RatMatrix` and reorder if needed. Input symbols arrive as 3-bit blocks (`cB`).

## Writer T: `thm12B_of_main` then `thm13B_of_easy` (files `Thm12B.lean`, `Thm13B.lean`)
Glue, as run 0428Z's writer T did for reader A (`Thm12.lean`, `Thm13.lean`: copy their structure). Import
`Machine4.BCompose` (it proves `anth_to_otmB_enc` from the stubs now; the stubs are replaced by the writers' theorems
later without changing its statement) and `Closure.Bridge4Lwe`, `Closure.Bridge4Lambda`, `Closure.Bridge4Ndmin`
(definitions `Bridge4.testB`; theorems `Bridge4.lwe_B`, `Bridge4.lambda1_B`, `Bridge4.ndmin_B`; sources in
`/home/claude/formalization/runs/2026-12-11T0228Z/A/lat4/bridge/`), `Machine4.DefsT`, `Machine4.DefsT13`. Points:
- Instance: `x : QL.P04.End.Numbers := ⟨n, q, k, m, p, α2, hq⟩` (`x.data = (n, q, k, m, p, α2)`), the basis `B`
  itself (reader B's columns are Anthropic's columns), `𝒪 := fun s => (Bridge4.testB O s).map some`; `Good` from
  `lwe_B` with `α = √α2`; `B.det ≠ 0` gives Anthropic's `HasIndependentColumns B`.
- Oracle: `Kof (ocomp (oA O) f)` obeys `𝒪`'s spec because `(oA O).prob (f (bitsOf S)) = O.acc (decB (bEnc (encSamples
  …))) = O.acc (encSamples …)` (`decB_bEnc`; prove reader B's `encSamples` and `encGap` are blank-free).
- Input: `w = encGap [n, k, m, p, q] [α2, d] B` is blank-free and `g (bEnc w) = bitsOf (x.data, B, d)`.
- Output: `pCorrect M w O.acc T yes` is `pAcc … true` or `pAcc … false` by the `if`; `anth_to_otmB_enc` gives equality
  for `true` and `≥` for `false`.
- Time: one real `C` (positive; reader B requires `0 < C`) for both the gap factor and the exponent (`√n · √(kn) =
  √k · n` as in `Thm12.lean`'s `gap_le`); `a (τ + |w| + 1)^E ≤ ⌊((n (ln n)^k)^C · (a' |w|^e))⌋₊` (Theorem 1.2) and
  `≤ ⌊n^(C k) · (a' |w|^e)⌋₊` (Theorem 1.3), using `n ≥ 3`, `|w| ≥ 1` and the frozen bound on `τ`.
Prove `thm12B_of_main'` with exactly the type of `Machine4.thm12B_of_main` (`BThmIface.lean`; check with
`example (hmain …) : type_of% (@Machine4.thm12B_of_main' hmain) = type_of% @ReaderLat4B.reading_thm_1_2 := rfl`),
then `thm13B_of_easy'` likewise.
