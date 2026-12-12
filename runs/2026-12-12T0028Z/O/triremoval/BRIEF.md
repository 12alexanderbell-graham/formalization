# O93 closure writers (run 2026-12-12T0028Z, auditor)

Goal: prove, in Lean 4 at OpenAI's pin (Lean 4.34.1, Mathlib d13f23b), that each blind reader's three theorems
follow from OpenAI's frozen theorem `OAI.SharpTerminalLeave.sharp_terminal_leave` (a conjunction of three
statements: L² convergence, convergence in probability, convergence of the normalized expectation, all about the
law of the number of edges left by the uniform triangle-removal process from K_n).

## Files (read them first)

* Frozen challenge: `/home/claude/work/s/ComparatorChallenges/TriangleRemoval.lean` (process `step`, `evolve`,
  `terminalLaw`, `expectation`, `probability`, `normalizedLeave`, `normalization`, `sharpConstant`).
* Readings (all three readers, verbatim): `/home/claude/work/s/Readings/triremoval.lean`
  (namespaces `ReaderA`, `ReaderB`, `ReaderC`). Do NOT edit readings or the challenge.
* Shared core, already compiled (module `Closure.TriCore`):
  `/home/claude/formalization/runs/2026-12-12T0028Z/O/triremoval/TriCore.lean`. Namespace `TriClosure`. Key results:
  `gr` (reader edge set → frozen graph), `pair_mem_gr`, `mem_gr`, `gr_sdiff`, `mem_triangles_gr`, `gr_complete`,
  `card_gr` (diagonal-free ⇒ same card), `step_map_gr` (a reader step of the standard shape maps under `gr` to the
  frozen `step`), `evolve_succ'` (frozen chain, first-step recursion), `sum_map_toReal` (pushforward of a finite
  expectation), and the bridge `expect_eq_of_map`: if `Q.map gr = terminalLaw n` and `Q` is supported on
  diagonal-free edge sets, then `∑ E, (Q E).toReal * g E.card = expectation n (fun G => g G.card)` for every
  `g : ℕ → ℝ`. Use these; add your own helper lemmas in your file.

## How to compile

`/home/claude/work/kcheck.sh <file.lean>` elaborates a file at the pin (about 20 s plus your proofs). Your file
starts with
```
import Closure.TriCore
import Readings.triremoval
```
Options: `autoImplicit` is false. Use `#check`/`exact?`/`apply?` freely while developing, in your file or a scratch
file under `/tmp/claude-0/` (remove them from the final file). Machine: 2 cores, 7 GB, shared with two other
writers: do not start more than one `lean` process at a time, and never `lake build` Mathlib.

## Rules

* No `sorry`, `axiom`, `opaque`, `native_decide`, `implemented_by`, `extern`, `set_option maxHeartbeats 0`. Before
  finishing, `grep -n "sorry\|axiom\|native_decide\|opaque" <file>` must find nothing, and the file must elaborate
  with no errors. End your file with `#print axioms` for each final theorem; the output must show only `propext`,
  `Classical.choice`, `Quot.sound`.
* The final theorems must have exactly these statements (the frozen theorem as hypothesis `H`, the reading as
  conclusion, via `type_of%`), in `namespace TriClosure`:
  ```
  theorem <R>_L2 (H : type_of% @OAI.SharpTerminalLeave.sharp_terminal_leave) : type_of% @<reading 1>
  theorem <R>_prob (H : type_of% @OAI.SharpTerminalLeave.sharp_terminal_leave) : type_of% @<reading 2>
  theorem <R>_expect (H : type_of% @OAI.SharpTerminalLeave.sharp_terminal_leave) : type_of% @<reading 3>
  ```
* If a reading claim is not implied by the frozen theorem (a genuine mismatch), do not force it: prove what you
  can, and report the exact gap with a Lean counterexample or the precise failing step.
* Work only in your own file. Report at the end: file path, final theorem names, the `#print axioms` output,
  and any helper lemma others could reuse.

## Plan that works (core lemma per reader)

Prove, for every `n` and every `g : ℕ → ℝ` (or every nonnegative `g` where that helps), that the reader's
expectation of `g (number of terminal edges)` equals `expectation n (fun G => g G.card)`. Then each theorem is
the matching frozen conjunct after rewriting the function pointwise in `n` (`Tendsto.congr`, `funext`).
Notes: frozen `normalization n = (n:ℝ) ^ (3/2 : ℝ)`, the readers' `(n:ℝ) ^ ((3:ℝ)/2)` is the same term;
`sharpConstant = 1 / (2 * Real.sqrt 2)`; frozen `probability n P` is `expectation n (fun G => if P G then 1
else 0)` with a classical `Decidable` instance (`unfold probability`, then handle instance mismatches with
`split_ifs`/`congr`/`by_cases`, not `rfl`).
The reader's chain: show its law after `k` steps maps under `gr` to `evolve (completeGraph n) k` (induction on
`k`, `PMF.map_bind`/`PMF.bind_map`, `step_map_gr` with the reader's triangle set, edge set of a triangle and
uniform PMF), and that every supported state is a subset of the reader's complete edge set (hence
diagonal-free): `PMF.support_bind`, `PMF.support_map`, `Finset.sdiff_subset`.
