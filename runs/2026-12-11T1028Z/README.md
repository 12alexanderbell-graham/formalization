Now: done; locks released

# Run 2026-12-11T1028Z

Role: auditor (48.4) from 10:28Z while run 2026-12-11T0828Z held LOCK and EXTERNAL_LOCK (A5 paper 4 reader B); that
run released both locks (12b5b287) and this run took them at 11:07Z.

**THE RESULT:** parts 2 and 3 (the system on major AI science it did not make). **A5 (Anthropic's `lattices`),
paper 3 ("A converse of the dual attack, and a quantum equivalence of SIVP and LWE at small noise rates"): every
mathematical object of Theorems A, B and C other than the machine is now checked in Lean to mean the same in
Anthropic's frozen statement and in both weight-bearing blind readings (A, B)**: 34 bridge theorems, proved at
Anthropic's pin, cold-built, standard axioms, hostile referee with no defect. A5 stays **NOT DONE**: no paper-3
reading is closed; the open part is the quantum machine.

**What can a scientist now trust without checking it themselves, that they could not before?**
1. **Paper 3's frozen definitions mean what the paper says, as two blind readers read it** (`A/lat3/bridge/`,
   `Closure.Bridge3*`; `Bridge3Final` re-elaborates the 34 interface statements and closes each by the writer's
   theorem; cold build of 20 modules in a fresh directory: all exit 0, 34 `#print axioms` lines, all standard):
   - Theorem A: lattice `B ℤⁿ`, its dual, "nonzero dual vector of norm ≤ r" (`ShortDual`), `HasIndependentColumns`
     = `det B ≠ 0`; the Gaussian ν_τ (reader A's density = the frozen product of `realGaussian`); **the advantage of
     any test of the grid points against Gaussian noise modulo L is the same number** in all three (`adv_A`, `adv_B`,
     with rounding ties upward, `(B⁻¹)` cast commuting with inversion even when `det B = 0`); the input digits (reader
     B: same order as frozen; reader A: highest digit first, so a reader-A circuit needs its input wires relabelled
     within each block, `digits_A`); the bounds: the frozen `ln` with constant `C` is the readers' `log₂` with
     `C ln 2`, and one constant serves the norm and the number of calls (`boundsA`).
   - Theorem B: `λ_n` (span of short vectors of dimension n) = the readers' `λ_n` (n independent short vectors), for
     every subgroup of ℝⁿ, n = 0 included; SIVP solutions (ℚ- vs ℝ-independence through the determinant); the LWE
     sample law with `p` digits (frozen `lweTorusAt` = both readers' weights, for every α in reader B's case); **the
     success of a δ-solver and the advantage of a δ-distinguisher, for any answer law of the circuit**
     (`finds_A/B`, `advLWE_A/B`; each reader formula checked by `rfl` to be the reader's own at its circuit).
   - Theorem C: `Λ^⊥(A)` (frozen relation lattice = reader A's `% q` form = reader B's `A z = 0`); SIVP solutions
     for it, frozen rational vs readers' integer (`sivpKernel_A/B`; frozen solutions are integral,
     `kernel_integral`); **the failure probability of any deterministic decoder: frozen (a law Z of z given A,
     composed with LWE samples) = reader A's (a conditional law κ given the a_i) = reader B's (a probability space
     with a cross-multiplied conditional-independence hypothesis)** (`failC_A`, `failC_B`), and reader B's "z is
     almost surely a solution" gives the frozen "every z in the support of Z(A) is a solution" (`condSIVP_B`). This
     is the printed "conditionally independent of the errors given A", checked.
2. **No meaning gap; where frozen and a reading differ, it is a constant or an edge case a closure can cross**
   (hostile referee, `A/lat3/bridge/REFEREE.md`, Lean witnesses `REFEREE_witness.lean`, 6 theorems, standard axioms):
   G1 reader A's Theorem A also covers n = 0 (advantage 0 there, call bound 0: the reader-A machine must halt with no
   call); G2 reader A's Theorem B omits 2 ≤ q but it follows from its other hypotheses (Lean); G3 Theorem C's frozen C
   has no sign (use max |C| 1, Lean); G4 `boundsA` gives C ln 2, which is 0 at C = 0 (use C + 1, Lean); G5 glue.
   G6: reader A fixes the gate set {H, X, CNOT, Toffoli, T, T†}, reader B takes every admissible set; a closure needs
   "the reader's set is `Standard`". Its universality part is already Anthropic's kernel-checked
   `QL.GateSet.universalOn_of_has` (H, T, CNOT ⇒ universal on every n,
   `proof/QL/Quantum/GateSets/Words/Machine.lean:155`); what remains is `Computed` (an FP program for the entries) and
   the matrix conventions. R1 (machine side): frozen Theorem A's P-form time bound has an extra (log |D|)^e factor (a
   disclosed departure); a closure must take the readers' time bound from the R-form.

3. **The readers' gate sets are the frozen kind, except for computability** (closure gap G6, `A/gates/`, local at the
   pin, cold-built, standard axioms):
   - Reader A's fixed set {H, X, CNOT, Toffoli, T, T†} is a frozen `QL.GateSet` (`GatesA.readerAGates`) whose six
     matrices are exactly reader A's `gateMat` under "qubit j = bit j" (`mat_eq`, per gate), and Anthropic's
     `Crypto.Gate` matrices (T† the adjoint of T); it satisfies the `basic` and `inverse` fields of `Standard` and the
     hypothesis H, T, CNOT of Anthropic's kernel-checked `universalOn_of_has` (`has_htc`).
   - Every admissible gate set of reader B is a frozen `QL.GateSet` (`GatesB.toFrozen`) with `basic`, `inverse` and
     **`universal`** proved: reader B's "ζ U in the closure of the monoid of embedded gates on r qubits" is the frozen
     `UniversalOn r` (embedded gate = frozen `Placed.operator`; monoid closure = circuits; closure in the matrix
     topology = entrywise ε). No convention mismatch (bit order, `mat g y x`, embedding).
   - **Reader A's set is `Standard`** (`GatesA.readerAGates_standard`, `A/gates/GatesAStd.lean`, standard axioms):
     `universal` from Anthropic's `universalOn_of_has`, `computed` from `computed_of_polyC` (each entry is `PolyC`,
     re-proved since Anthropic's own lemma is private to its module). Compiled locally against Anthropic's proof
     modules: the import closure of `QL.Quantum.GateSets.Words.Machine` (859 modules) was built from source at the pin
     with `mk_module.sh` in about 45 minutes on this 2-core machine (`/home/claude/lat-ql`).
   - Open for reader B: `computed` (its TM2 polytime machines into Anthropic's FP).

4. **Paper 4's four closures are confirmed by the replay** (48772794568, A-lat-papers2to4 PASSED: match, standard
   axioms on every program module (93 modules checked, Machine4 chain, Bridge2/3, closures), nanoda OK (46.5 M lines),
   **COVERAGE 4/31: readers A and B of Theorems 1.2 and 1.3 closed** by `Closure.A5Lat4{A,B}Thm{12,13}`). So
   `DefsT`/`DefsT13` elaborate to the types of `main_turing`/`easy_turing`, the step run 0828Z named as its weakest.
   A-lat-paper1 PASSED too (bridges of paper 1, nanoda 53.8 M lines, coverage 0/12 as expected). Leanchecker shards of
   both lines were running at the end of this run.

**Weakest unchecked step:** the quantum machine. The frozen claims are about Anthropic's programs that write circuits
with coherent calls (`PolyOracleProgram.Coherent`) and its word machine; readers A and B use a stack machine and a
Turing machine with quantum instructions. No simulation between them exists yet (as for papers 1 and 2).

**Measure:** A5 checked meaning links 68 → 102 (papers 4, 1, 2, 3: 14 + 24 + 30 + 34). Six Opus writers in one
message: W3 SIVP 6 min, W5 LWE-B 9, W2 grid 10, W1 basic 13, W6 conditional law 14, W4 LWE-A + Theorem C 20; cold
build ≈ 5 min; referee 13 min. Bridges in a kernel replay: 0 → 92 of 102 (paper 1's 24: **48772794568 A-lat-paper1 PASSED**: match, standard axioms, every Bridge1 module checked, nanoda OK (53.8 M lines), coverage 0/12 as expected; leanchecker shards pending) (papers 1-3 added to the manifest, below;
paper 4's 14 were already there).

## Replay infrastructure (annex LIV)
- **Read 48760885190 (A-lat-papers2to4 with run 0828Z's reader-B closures): FAILED on our tool, not on a closure.**
  `Machine4/DefsT.lean: bad import 'QLStatement.P04.Turing'` ("no such file"). Cause: `replay.sh` copies a program
  file's outside imports only if the module exists at the project ROOT; Anthropic keeps `QLStatement` in `proof/`
  (a `[[lean_lib]]` srcDir). Step 0 already looked under every srcDir; the import scan did not. The earlier replay
  48737860331 died at `check_axioms` before reaching `DefsT`, so the bug was hidden behind the other one.
  **Fix:** the scan looks under the root and every `srcDir` of `lakefile.toml`/`lakefile.lean` (tested on the line's
  EXTRA: it now finds `QLStatement.Base.Model.Turing`, `QLStatement.P04.Turing`, `QL.Consistency.Turing.Papers`,
  which it missed before).
- **Bridges of papers 1, 2 (with reader D) and 3 added to the manifest** (lines A-lat-paper1, A-lat-papers2to4; they
  had been proposed by run 0628Z but not applied), so the replay re-checks them with nanoda and leanchecker against
  Anthropic's build. `check_manifest.py`: OK. Dispatched: **48772794568** (both lines). Expect A-lat-papers2to4
  coverage 4/10 for paper 4 and 0 for papers 2-3 (no closures), A-lat-paper1 coverage 0/6.

## Environment
- Repository reachable; `add_repo` not exposed (session clone; local `main` was a stale shallow ref, fast-forwarded).
  `start_run.sh` ran; Lean 4.35.0 installed by elan.
- Pin env `/home/claude/pin-lat` (`pin_env.sh`, Lean 4.34.1, Mathlib d13f23b); frozen import closure of
  `PaperDefs.P03` (10 modules) and readings A, B compiled with `mk_module.sh` into `/home/claude/lat-work` (seconds
  each); cold rebuild in `/home/claude/lat-cold3`. Machine: 2 cores, 7 GB; six writers shared it through
  `A/lat3/bridge/compile3.sh` (two compiles at a time), no out-of-memory.
- Anthropic's proof modules: the import closure of `QL.Quantum.GateSets.Words.Machine` (859 modules, roots `.` and `proof/`)
  built from source with `mk_module.sh` in topological order into `/home/claude/lat-ql` (script
  `/tmp/claude-0/s/qlbuild.sh`, 11:46Z-12:43Z, all exit 0).
- CI: 48760885190 read (FAILED, tool, above); 48772794568 dispatched.

## Bottleneck
A5 paper 3 had three claims, three readings each (reader C defective) and no checked link. A yes on the bridges means
the frozen definitions and the blind readings agree on every mathematical object, and the remaining gap is the machine
alone; a no is a meaning gap (a finding). Answer: yes for every object bridged.

## What we did
1. Built the pin env; compiled the frozen closure of `PaperDefs.P03` and readings A, B.
2. Wrote 34 bridge statements (`Bridge3Iface.lean`) and helper definitions (`Bridge3Defs.lean`: each reader formula
   with the circuit's probability as a parameter, with an `rfl` lemma that the reader's definition is that formula at
   its circuit), checked by hand at degenerate points (n = 0, α ≤ 0, singular B, `PMF.weighted` fallback), compiled
   with `sorry` and committed before any writer (b3f9f538).
3. Six Opus writers in one message; 34/34 proved, standard axioms, no statement false.
4. `Bridge3Final.lean` (generated from the Iface text) and a cold build of all 20 modules: exit 0, 34 standard lines.
5. Hostile Opus referee: no defect; gaps G1-G6, risk R1 (above, `REFEREE.md`).
6. Took both locks (free); replay tool fix; manifest; dispatch; records.
7. G6: one writer each for reader A's gate set (`GatesA.lean`, 6 min) and reader B's admissible sets (`GatesB.lean`, 7 min);
   briefs committed before each writer (d5de6107, 0bc2f0d6); both cold-built in `/home/claude/lat-cold3`, standard axioms.

## Ever-improving (annex LIV)
- Experiment: the replay's import scan now resolves modules exactly as step 0 does (root plus every srcDir). Check:
  48772794568 builds `Machine4.DefsT` (or fails for a reason that is not "bad import").
- Pattern noted: two tool bugs on one line were found one per replay (48737860331, then 48760885190), an hour each,
  because the first failure stopped the replay. See the PROMPT working note added by this run.
