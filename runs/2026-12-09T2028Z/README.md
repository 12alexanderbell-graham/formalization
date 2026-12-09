Finished (22:25Z). Records: this README, a CHANGELOG append. Nothing left running.

# Run 2026-12-09T2028Z (auditor)

Role: 48.4 auditor. Run 2026-12-09T1828Z holds `LOCK` and `EXTERNAL_LOCK` (heartbeat 21:38Z, Now: O160 wave 6). This run wrote only in `runs/2026-12-09T2028Z/` plus a `CHANGELOG.md` append.

**THE RESULT:** part 3 (the gates on AI science the program did not make). Run 1828Z declared O6 DONE with nanoda passing only through the program's own 20-line patch (`scripts/external/nanoda_letfv.patch`), and named that patch the weakest unchecked step: tested on one small file with two mutants, not on the Lean Kernel Arena. This run attacked the patch.

**What can a scientist now trust without checking it themselves, that they could not before?** That the second kernel behind O6's verdict is not weaker than the one the Lean Kernel Arena tests. On the Arena's 223 tests the patched nanoda gives exactly upstream nanoda's verdicts (90 of 90 must-reject tests rejected). On 5,260 mutants of let expressions, judged by the official Lean kernel, it agreed with the official kernel every time it gave a verdict, and it accepted no mutant the official kernel rejects. That includes 26 mutants of the O6 declaration the patch was written for.

**Weakest unchecked step:** mutation tests are only as strong as their mutations. Eight mutation kinds, plus targeted corpora written against the patch's two new code paths, but no proof that the patch is sound. The official kernel was run on only 3 of the 26 O6 mutants (it takes 131 s each), because rejections cannot be unsound. Three O6 mutants ended with the checker killed for memory, as the official kernel was on the one tried, so they gave no verdict.

**Measure:** 5,260 let mutants, none accepted by the patched nanoda where the official kernel rejects, and no disagreement wherever both gave a verdict: 1,126 (handwritten corpus) + 4,079 (Init/Std, 142 declarations) + 29 (argument order), each judged by the official kernel, upstream and patched nanoda, + 26 (O6: patched on all, official on 3). Arena: 223 tests, patched = upstream on 223.

## Environment
- Repo reachable; `add_repo` not exposed; clone present but shallow (50 commits): unshallowed, local `main` reset to origin/main (every local commit was on origin).
- Clock: started 20:28Z.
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

## 4. O6 itself: mutants of the declaration the patch was written for (`letfv/mutate_big.py`)
OpenAI's library at 3344da5 (sparse checkout of `lean/`), Mathlib d13f23b from the pin's cache (`scripts/external/pin_env.sh`), the 68 OAI modules in the import closure of `IntervalContraction` compiled locally with Lean 4.34.1 and `autoImplicit false` (about 50 minutes on 2 cores). Export of `OAI.SquareDifference.source_ordered_contraction` (the declaration whose `let d := Fintype.card TupleVertex` sent upstream nanoda out of memory): 9,267,073 lines, 63,764 declarations, 32 lets inside the declaration (`letfv/sq_lets.txt`). `mutate_big.py` reads expression lines on demand and deduplicates new nodes against all 8.8 million existing ones through 64-bit hashes, so a mutant is never rejected for a duplicated node.
- **Controls:** the unmutated export with the declaration moved to the end: patched nanoda accepts (84 s), the official kernel accepts (131 s) (`letfv/sq_identity_log.txt`). The meaning-preserving `nondep-flip` on `d` and on `K`: both accepted by both (`letfv/sq_flip_results.tsv`), so the rejections below are not a reaction to any edit of the declaration.
- **26 mutants** at six lets: `d`, `M`, `K`, `L`, `H` (natural numbers; `value-succ` replaces the value v by `Nat.succ v`) and the proof `hR`, plus literal changes and variable redirections (`letfv/sq_results.tsv`):

| let | mutants | patched nanoda | official kernel (run on 3) |
|---|---|---|---|
| `d := Fintype.card TupleVertex` | 4 | 3 rejected, 1 killed (out of memory) | `value-succ`: killed (out of memory); `body-lit`: rejected |
| `M := smallModulus ps` | 4 | 2 rejected, 2 killed (out of memory) | not run |
| `K`, `L`, `H`, `hR` | 18 | 18 rejected | not run |

  **The patched checker accepted none of the 26**; the official kernel never accepted one either. "Killed" means the 7 GB session's memory cgroup stopped the process at 4.5 GB (`letfv/sq_oom_dmesg.txt`): `d := Nat.succ (Fintype.card TupleVertex)` makes the proof compare `Nat.succ (card)` with `card`, and both kernels then evaluate the card of a type with (24!)^161 elements. The official kernel ran out of memory on that mutant too, so this is the proof's arithmetic, not a defect of the patch; in the replay a kill is a FAIL, never a pass.

## 5. What this does not show
- Soundness of the patch is tested, not proved. The mutation kinds edit let nodes and their immediate uses; a defect that needs a different shape of term would not be found. Section 1 is a reading of the code, not a proof.
- Completeness: the patched build agreed with upstream on every test where upstream finished, but `perf/*` Arena tests were not built, so whether keeping let variables (which blocks the Nat-literal shortcut on terms that mention them) slows other libraries is not measured.
- The judge's nanoda (`scripts/nanoda_checked.sh`, pin 8de7e0c) was not touched (it is on the holder's Next list). The Arena run here is evidence for its bump: upstream 7aa17cf rejected all 90 must-reject tests.

## Proposed record updates for the lock holder
- `validation/EXTERNAL_O.md`, row O6, append: "Run 2026-12-09T2028Z (auditor): the let-fvar patch attacked. Lean Kernel Arena (86534a8, 223 tests): patched = upstream 7aa17cf on all 223, 90/90 must-reject tests rejected. 5,260 let mutants (handwritten, Init/Std, and 26 of `source_ordered_contraction` itself at OpenAI's pin) judged against the official kernel (`leanchecker --from-export`, Lean 4.35.0): the patched build never accepted a mutant the official kernel rejects and never disagreed where both gave a verdict. `runs/2026-12-09T2028Z/README.md`."
- PROMPT working note: "**A change to an independent checker is judged by differential mutation against the official kernel** (run 2026-12-09T2028Z, the nanoda let-fvar patch). `leanchecker --from-export <file>` (Lean ≥ 4.35) is the official kernel on a lean4export file. `runs/2026-12-09T2028Z/letfv/mutate.py <export> <out> <leanchecker> <checker A> <checker B>` mutates every let (value, type, body, variable, inline) and judges each mutant by all three. `mutate_big.py` does the same for one declaration of a multi-million-line export (on-demand reads, hash dedup, official kernel only on accepted mutants). The Lean Kernel Arena's tests build with `python3 lka.py build-test 'tutorial' 'bugs/*' 'corner-cases/*' 'other/*'` (about 5 min) and run with `letfv/arena_run.py`. A mutant that makes a proof compare a changed value with `Fintype.card` of a huge type kills both kernels for memory: count it as no verdict, never as a rejection."
- Optional: move `mutate.py`, `mutate_big.py` and `arena_run.py` to `scripts/external/` so a future checker change (the judge's nanoda bump, another patch) runs the same test.
