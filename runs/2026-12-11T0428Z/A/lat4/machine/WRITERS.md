# Writer brief (run 2026-12-11T0428Z, A5 paper 4: the machine)

Goal of the whole chain (later runs finish it): from Anthropic's `QL.P04.End.main_turing` (a `QL.OracleTuring k Q`)
to reader A's `ReaderLat4A.POTM`. This run: the three general pieces below. Plan: `../../../../2026-12-11T0228Z/A/lat4/PLAN.md`.

Common to every writer:
- Environment: Anthropic's pin (Lean 4.34.1, Mathlib d13f23b) at `/home/claude/pin-lat`; compiled modules in
  `/home/claude/lat-work` (`Readings.Lat4A`, `Machine4.Model`, `Machine4.IfaceA`, `Machine4.IfaceB`, Anthropic's
  `QLStatement.Base.Model.Turing` and its imports). Sources (read-only): reader A
  `runs/2026-12-11T0028Z/A/lat4/A/reading.lean`; the models `runs/2026-12-11T0428Z/A/lat4/machine/Model.lean`;
  Anthropic `/home/claude/outside/z23/lattices/` (`PaperDetails/Common/Turing.lean`, `PaperDetails/Common/Parties.lean`,
  `proof/QLStatement/Base/Model/Turing.lean`, `proof/QLStatement/Base/Machine/Turing.lean`, `PaperDefs/Common/Programs.lean`).
- Compile one module (from `/home/claude/formalization`):
  `scripts/external/mk_module.sh /home/claude/lat-work Machine4.<Name> <absolute path of your file> /home/claude/pin-lat`
  Your file lives in `runs/2026-12-11T0428Z/A/lat4/machine/<Name>.lean`. Compile your own modules only; do not edit any
  other file. Deprecation warnings are fine. You may split your work into several modules `Machine4.<Name>…`.
- Statements: copy them verbatim from `IfaceB.lean` / `IfaceA.lean` (same names, namespace `Machine4`) into your module,
  which imports `Machine4.Model` (and, writer A, `QLStatement.Base.Model.Turing` and `Machine4.IfaceA` for `Kof`;
  then name your theorem `stageA'` with the identical type, and end with `example : <type> := stageA'`-style check).
  Helper definitions and lemmas are free.
- No `sorry`, `axiom`, `native_decide`, `implemented_by`, `extern`. End the file with `#print axioms` of each main theorem.
- If a statement is false, stop and reply with the counterexample (a Lean proof of its negation if you can).
- The machine has 2 cores and 7 GB shared by three writers: one compile at a time per writer, no `lake build`, no
  `import Mathlib` re-elaboration loops faster than needed (each compile loads Mathlib, about 1-2 minutes).
- Work in stages and keep a compiling file: first the construction (definitions) with `#eval`/`decide` tests on a tiny
  machine where possible, then the step lemma, then the run lemma, then the time bound. If time runs short, return the
  best compiling file with the remaining gaps as explicitly named `sorry` lemmas and say exactly which remain.

Writers:
- **B1 `Machine4.Fold`: `ztm_to_ntm`.** Fold each two-way tape at cell 0 onto a one-way tape over
  `Γ' := (Option Γ × Option Γ × Bool)`-style symbols (cell i holds positions i and −(i+1), plus a cell-0 mark), keep in
  the state which half each head is on. One NTM step per ZTM step (the first step may also write the cell-0 marks:
  all heads start on cell 0). Prove a simulation relation between configurations, then `haltProb` at every budget
  `N` equal (exact, 1:1), so `outProb` equal; `haltsWithin` transfers with `a = 1` or `2`.
- **B2 `Machine4.OneTape`: `ntm_to_potm`.** K one-way tapes over `Option Γ` (Fintype Γ) onto reader A's ONE work tape
  over `Option Bool`. Suggested layout: super-cell j = K blocks, block i = w cells coding `Option Γ` of tape i at cell j
  (w fixed by `Fintype.card`) + 1 head-mark cell; a left-end mark before super-cell 0 if useful; the used region grows
  by at most one super-cell per simulated step. One simulated compute step = sweep right over the used region reading
  the K marked symbols into the state, then sweep back writing and moving the marks; flip and query states are passed
  through as one POTM step each (POTM's `flip`/`query` read nothing of the work tape), input and query tapes are
  driven exactly as by the NTM (do the NTM's input/query moves during the step, e.g. at its end, holding them still
  during the sweeps). Prove: (i) `haltProb M' N' (init) ≤ haltProb M N' (init)`-type bound in one direction and
  `haltProb M N ≤ haltProb M' (S N)` in the other with `haltProb` monotone in the budget, hence `outProb` equal;
  (ii) the time bound `a (N+1)²` (used region ≤ c (N+1) super-cells after N steps). `potm_haltsWithin_mono` is
  proved in `IfaceB.lean` (reuse it). The reader's `haltProb` is not obviously monotone in `N`; prove it.
- **A `Machine4.StageA`: `stageA`.** Simulate Anthropic's machine step for step on a ZTM with the same k + 3 tapes
  (plus companion tapes if useful), choosing the alphabet `Γ`. Points that carry the proof:
  1. Coins: in `party τ xs = .draw (coins τ) (onTape …)` the coins sit on tape 1 at cells 0..τ−1. The head of tape 1
     moves by at most one cell per step, so the fresh (never visited) nonnegative cells are visited exactly in the
     order 0, 1, 2, …: keep the frontier j (e.g. a mark on the companion of tape 1). When Anthropic's tape-1 head is
     at the frontier, the ZTM does one `flip` and writes the bit. Within τ steps the head never reaches cell τ, and
     negative cells are blank. So the ZTM's lazy coins at frontier j equal `coins τ` conditioned on its first j bits:
     prove by induction on the remaining steps that the ZTM's `haltProb` from a configuration with revealed prefix ρ
     equals the average over the uniform rest of the Anthropic value on the tape `ρ ++ rest`.
  2. Oracle: `law` runs with `(Kof O).logging`; `Kof O` ignores the history, so first prove that
     `((t.run (Kof O).logging l).map (·.1)) = t.call (fun s => Kof O [] s)`-type lemma (no dependence on the log).
  3. A call (`verdict false` at step budget n+1): copy `string (T 2)` (from the head to the first blank) onto the query
     tape (cells 0.. then a blank after it, so `tapeContent` is exactly that string), one `query` step, then replace
     tape 2 by `tape (bitsOf b)` (b = the answer: `bitsOf true = [true,false,false]`, `bitsOf false = [false]`), i.e.
     erase every nonblank cell of tape 2 (keep a visited-region mark on a companion track to know where to stop) and
     write the answer at the head, then continue in `M.resume`. Each call costs O(τ) steps; at most τ calls.
  4. Start: copy the input tape onto tape 0 (input from cell 0), return the head; Anthropic's tape 0 holds `xs`.
  5. Halt (`verdict true`): accept iff `string (T 0)` is `[true,false,false]` (read at most 4 cells), else reject.
  6. Time: `a (τ + |xs| + 1)²`.

## Round 2 (translators; stubs in `IfaceC.lean`, frozen before the writers start)

Same common rules. Import `Machine4.IfaceC` for `Spec`, `Spec.Computes`, `ocomp` (compiled in `/home/claude/lat-work`),
prove your theorem under the name `<stub name>'` with exactly the stub's type, and end with
`example : type_of% @<stub>' = type_of% @<stub> := rfl` and `#print axioms <stub>'`. Four writers share the machine.
- **Q `Machine4.Query`: `ztm_query`.** M' keeps M's query tape on a work tape of its own (a two-way ZTM tape plus a
  left-end mark to emulate the clamp at cell 0), holds T's stacks on further work tapes (a stack = a tape whose top
  is under the head: pop = read, blank, move right; push a constant list = move left and write, one cell per step),
  and at each `query` state of M: copies `tapeContent` of M's query tape onto stack k₀ (first letter on top), runs T
  to `done`, writes the letters of stack k₁ onto the real query tape from cell 0 followed by a blank, asks, and clears
  T's stacks; every other step of M is one step of M'. Time: a query string has length ≤ N.
- **I `Machine4.Input`: `ztm_input` and `Spec.computes_length`.** M' first copies the input tape onto stack k₀, runs T,
  moves stack k₁ onto a work tape that then plays M's input tape (read-only, cells 0…, blank beyond, a left-end mark
  for the clamp at cell 0), then simulates M step for step.
- **F `Machine4.QueryXd`: `queryXd`.** Read `PaperDefs/Common/Encodings.lean` (`BinaryTree`, `prefixCode`, `Enc` of
  ℕ, ℤ, `ZMod`, pairs, lists, `∀ i, β i` as the list of the pairs `⟨i, f i⟩`, `Matrix`) and reader A's `encNat`,
  `selfDelim`, `encSample`, `encSamples`. `bitsOf S` is the prefix code of `(rows, b)`; f must output, for each i,
  the values of row i then of b_i, each as `encNat (ZMod.val _)` (Anthropic writes a `ZMod q` element as
  `(q, (sign, |val|))`, so f drops q, the sign bit and the indices). Define f as a Lean function on strings (e.g. by
  a parser), prove the equation on `bitsOf S` first (pure list reasoning), then build the stack machine and prove
  `Computes` (any polynomial: e.g. move b's list to a second stack, then interleave).
- **G `Machine4.InputXd`: `inputXd`.** The reverse direction for the input: parse reader A's self-delimited stream
  (`encNat` ×5, `encRat`, `encBasis` row by row, `encRat`) and write Anthropic's `bitsOf` of
  `((n,q,k,m,p,a²), Bᵀ, d)` (`Enc ℚ` = (num, den), `Enc ℤ` = (sign, |·|), the matrix = list over rows i of
  `⟨i, list over j of ⟨j, entry⟩⟩`, indices as `Enc ℕ`). Note the transpose: row i of Anthropic's matrix is column i
  of reader A's basis. Define g by a parser, prove the equation, then the stack machine (transpose with a counter
  stack; polynomial time, any degree).
