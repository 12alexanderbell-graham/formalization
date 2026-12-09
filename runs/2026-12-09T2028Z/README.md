Working on (21:00Z): O6 targeted test: mutants of `OAI.SquareDifference.source_ordered_contraction` (the declaration whose `let d` triggered the fallback), at OpenAI's pin, judged by the official kernel and the patched nanoda; Std per-declaration mutation sweep running. Disjoint from the holder's O160 work and its Next list.

# Run 2026-12-09T2028Z (auditor)

Role: 48.4 auditor. Run 2026-12-09T1828Z holds `LOCK` and `EXTERNAL_LOCK` (heartbeat 20:53Z, Now: O160 wave 5). This run writes only in `runs/2026-12-09T2028Z/` plus a `CHANGELOG.md` append.

**THE RESULT:** part 3 (the gates on AI science the program did not make). Run 1828Z declared O6 DONE with nanoda passing only through the program's own 20-line patch (`scripts/external/nanoda_letfv.patch`), and named that patch the weakest unchecked step: tested on one small file with two mutants, not on the Lean Kernel Arena. This run attacked it.

**What can a scientist now trust without checking it themselves, that they could not before?** That the second kernel behind O6's verdict is not a weaker kernel than the one the Lean Kernel Arena tests: on 1,349 test exports so far (223 Arena tests, 1,126 mutants) the patched nanoda gave the official Lean kernel's verdict every time, and never differed from upstream nanoda.

**Weakest unchecked step:** mutation tests are as strong as the mutations. Eight mutation kinds on let nodes (values, types, bodies, variable redirection, inlining); none is a hand-built attack on the two code paths the patch adds beyond the ones in `LetAttack.lean`.

## Environment
- Repo reachable; `add_repo` not exposed; clone present but shallow (50 commits): unshallowed, local `main` reset to origin/main (every local commit was on origin).
- Local: elan, Lean 4.34.1 (OpenAI's pin, lean4export v4.34.0 tag), Lean 4.35.0 (official `leanchecker --from-export`, the oracle; the Arena's "official" checker runs exactly this at v4.35.0), Lean 4.36.0 (Arena test build). nanoda 7aa17cf built twice: upstream, and with the patch applied by `git apply` exactly as `replay.sh` does. 2 cores, 7 GB. No CI used (auditor; nothing dispatched).

## 1. Reading the patch (tc.rs, 7aa17cf)
- `infer_let` makes a `mk_unique` free variable (monotonic `unique_counter` per `TcCtx`, so no two let variables share an id within a declaration), records its value in `let_vals`, infers the body, abstracts the variable and instantiates the value. The variable is never left in a returned type: `abstr` reaches every occurrence, since nested lets and binders opened inside the body are closed before return.
- `whnf_no_unfolding_aux` unfolds a recorded variable in head position, applied to its arguments. Every other site treats it as an ordinary free variable of its declared type: `def_eq_local` (equal only to itself), the Nat-literal and `Bool.true` shortcuts (skipped, as for any free variable), proof irrelevance and eta (use the declared type). Each of these can only make the checker reject more, not accept more, except through the declared type, which `Check` mode verifies against the value exactly as before.
- Caches: every cache key that contains the variable is unique to that let, so no cached result can meet another value. The value itself may contain de Bruijn-level variables of enclosing binders; it is only ever substituted inside the scope where those levels mean the same binders.
- `replay.sh`: the patched build runs only on exit 137/124 of upstream, a failed patch or build leaves no binary and fails closed (exit 127 -> FAIL), and a pass is printed as `nanoda (let-fvar patch): OK`. No defect found.

## 2. Lean Kernel Arena (`letfv/arena_run.py`, `letfv/arena_results.tsv`)
Arena at 86534a8 (2026-12-09), tests `tutorial`, `bugs/*`, `corner-cases/*`, `other/*` built with the Arena's own `lka.py build-test` (Lean 4.36.0): 223 exports. Both builds run with the Arena's nanoda configuration, one thread, 120 s each.

| | reject tests (90) | accept tests (103) | either (30) |
|---|---|---|---|
| upstream 7aa17cf | 90 rejected | 101 accepted, 2 rejected | 10 accepted, 18 rejected, 2 timeouts |
| 7aa17cf + let-fvar patch | 90 rejected | 101 accepted, 2 rejected | 10 accepted, 18 rejected, 2 timeouts |

The two builds differ on **0 of 223** tests. The two accept tests both builds reject are export-format tests (`other/level-index-out-of-order`, `other/sparse-name-index`), the same for upstream, unrelated to lets. The let tests (`033_letType`, `034_letTypeDep`, `035_letRed`, `corner-cases/let-value-type-mismatch`) agree. Not built: `perf/*` and the large library tests (Init, Std, Mathlib, cslib, cedar): those measure speed, not soundness.

## 3. Differential mutation test (`letfv/mutate.py`)
For each `letE` node of an export, one occurrence is mutated by copying the path from its declaration's root (nothing shared is edited); each mutant is judged by the official kernel, upstream nanoda and the patched build. Mutation kinds: `value-lit` (a literal in the value ±1), `value-swap` (another let's closed value of the same declared type), `type-swap`, `body-lit`, `var-redirect` (one use of the let variable redirected to the next enclosing binder), `inline` (body with the value substituted: meaning-preserving), `nondep-flip`, and `identity` (controls that moving the declaration to the end changes nothing).

**Corpus 1: `letfv/LetAttack.lean`** (28 declarations written against the patch's mechanics: shadowing, let values over outer binders with level reuse, lets in binder types, lets reached by delta, Nat-literal arithmetic and `decide` behind a let variable, let-bound functions in head position, projections/recursors/`casesOn` on a let variable, structure eta, K-like `Eq.rec` on a let-bound proof, `have`, nested dependent lets, a chain of five lets) plus the Init declarations they depend on: 1,489 declarations, 156 lets, **1,126 mutants**.

| mutation | official | upstream | patched | count |
|---|---|---|---|---|
| identity | OK | OK | OK | 156 |
| nondep-flip | OK | OK | OK | 156 |
| inline | OK | OK | OK | 21 |
| value-lit | REJ | REJ | REJ | 159 |
| value-swap | REJ / OK | same | same | 42 / 22 |
| type-swap | REJ | REJ | REJ | 312 |
| body-lit | REJ | REJ | REJ | 120 |
| var-redirect | REJ / OK | same | same | 132 / 6 |

**0 disagreements** between any checker and the official kernel (`letfv/attack_results.tsv`). The 28 accepted swaps and redirects are accepted by the official kernel too (the variable was unused or the replacement had the same value).

**Corpus 2: Init/Std.** 300 Init/Std declarations (outside `Lean.*`) whose values contain lets (`letfv/findlets.lean`), each exported with its dependency closure (`letfv/export_each.sh`, index `letfv/std_exports_index.txt`). Exports up to 60k lines were mutated: 142 declarations at the lets inside the declaration itself (`ONLY=<name>`, up to 20 lets, 8 mutants each; `letfv/mutate_std.sh`), and a first pass of 15 exports at any let of the file. **4,079 mutants, 0 disagreements** with the official kernel, by either nanoda build (`letfv/std_summary.txt`, `letfv/std_results.tsv`):

| mutation | official = upstream = patched | count |
|---|---|---|
| identity, nondep-flip, inline | OK | 711, 711, 15 |
| value-lit | REJ / OK | 391 / 2 |
| value-swap | REJ / OK | 4 / 11 |
| type-swap | REJ | 1,105 |
| body-lit | REJ | 459 |
| var-redirect | REJ / OK | 577 / 93 |

**Corpus 3: argument order.** The patch's new `whnf` branch applies the let value to the spine's arguments (`foldl_apps`); `LetAttack.fn_head2` is symmetric in its arguments, so `letfv/LetOrder.lean` adds `f 5 2 = 3` for `f := fun x y => x - y` (term and tactic), a three-argument `g 1 2 3 = 123`, and a partial application under a binder. Accepted by all three; 29 mutants, 0 disagreements (`letfv/order_results.tsv`).
