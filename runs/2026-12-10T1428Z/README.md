Finished (16:25Z; locks released at the final commit).

# Run 2026-12-10T1428Z

Role: started at 14:28Z as 48.4 auditor under run 2026-12-10T1228Z's locks (heartbeat 14:16Z, Now: A-vpvnp blind readers). That run released both locks at 15:11Z (2367d8d0); this run took `LOCK` and `EXTERNAL_LOCK` at 15:30Z (5ea48155) and is the holder from then on.

**THE RESULT:** parts 2 and 3 (the system on major AI science it did not make). Two of the largest outside claims judged so far were attacked by referees that did not write the verdicts, and closed: OpenAI's Lean disproof of the smooth four-dimensional Poincaré conjecture (O161) and Anthropic's VP ≠ VNP (A2). Both are now DONE (statement level). One gate defect found by the referee and fixed: the replay's axiom check read axiom lists cached by the outside build, not the proofs.

**What can a scientist now trust without checking it themselves, that they could not before?**
1. **O161:** OpenAI's Lean proves that some smooth (C^∞) four-manifold is homeomorphic to the round S⁴ and not diffeomorphic to it, with Mathlib's own notions of manifold, sphere and diffeomorphism and with the standard axioms only.
   - Checks: match, nanoda and leanchecker 24/24 on the proof, plus a fresh Lean-kernel replay of the target's 134,796 constants by the referee.
   - Coverage: every blind reading is closed from it, 8/9 by the replay gate. The ninth was proved false as written (a reader error) and its intended form is closed here.
2. **A2:** Anthropic's Lean proves VP ≠ VNP over every field, with the standard textbook definitions (general arithmetic circuits, equality as polynomials, Valiant's VNP). It also proves a superpolynomial bound on circuit size, m^(c·(log m)^(1/3)) for the permanent and the Hamiltonian cycle polynomial.
   - What the bound does not give: its constant is c = 1/1600², so below about m = 2^(10^20) it says no more than the trivial count of inputs. The theorem is asymptotic only.

**Weakest unchecked step:** the meaning of Mathlib's own definitions (smooth manifold, `Diffeomorph`, the sphere's atlas; `MvPolynomial`). The statements are read against them by three blind readers and a referee each, but no one checks Mathlib's definitions against the textbook ones, and neither verdict can be stronger than they are. Beyond that, only a soundness bug shared by Lean's kernel and nanoda.

**Measure:** outside claims DONE at statement level: target A 1 → 2 (A1, A2); target O +1 (O161). The replay's axiom gate no longer rests on data the outside build wrote. Control: an extra axiom fails both the cached and the walked check; the O161 target walks 132,908 constants to the standard three.

## Environment
- Repo reachable; `add_repo` not exposed. The clone was shallow and detached, with a stale local `main`. That `main` was kept as `backup/local-main-stale` and reset to origin/main; `start_run.sh` then ran.
- Lean 4.35.0 is the repository's toolchain. The pin environment `/home/claude/pin` has Lean 4.34.1 and Mathlib d13f23b.
- OpenAI's release at 231fff3d8 (`/home/claude/oai-math`); Anthropic's zeta-23-lean at 6bb031d7e (`/home/claude/zeta`, vp-vnp only); the O-smoothpoincare replay's build artifact (`/home/claude/art/sp`, 2,546 oleans).
- 2 cores, 7 GB. Subagents: two Opus referees.
- `vm.max_map_count` was 65,530, which broke a local import of Mathlib plus OpenAI's closure. Raised to 262,144; see section 3.

## Bottleneck
At 14:28Z the holder was on A-vpvnp. The newest frozen claim was O161, the smooth Poincaré disproof, the largest claim the program has judged, and it had no outside referee yet. A yes would make the verdict rest on the kernel and on Mathlib's definitions only. A no would be a finding. After the release at 15:11Z, the holder's Next named the O161 and A2 verdicts and the message to Alexander.

## 1. O161: hostile audit of the trust base (`O161/`)
- **Closure scan** (`scripts/closure_scan.py`, `O161/closure_scan.txt`): the import closure of `OAI.Geometry.SmoothPoincare` is 2,545 OpenAI files, 417,326 lines, plus Mathlib and 9 Lean core modules; no other package.
  - Zero `axiom`, `sorry`, `admit`, `native_decide`, `implemented_by`/`extern`, `csimp`, `unsafe`, or kernel-bypass options.
  - 4 `opaque` and 2 `partial` (meta code), attribute registrations, and `backward.isDefEq` options: all elaborator-side.
- **Notations at the pin** (Mathlib d13f23b): the `∞` in `IsManifold (𝓡 4) ∞` and in `≃ₘ⟮𝓡 4, 𝓡 4⟯` (`Diffeomorph.lean:93`) is `((⊤ : ℕ∞) : WithTop ℕ∞)`, i.e. C^∞, not the analytic `ω` (`FTaylorSeries.lean:118-120`).
- **Import level:** Lean's `importModules` defaults to `.private`, so the tools see theorem bodies of `module` files.
- **Referee** (Opus, fresh, `O161/REFEREE.md`, checks in `O161/referee_checks/`): VERDICT no defect found.
  - It restated the claim with Mathlib names only (compact, T2, second countable, C^∞, homeomorphic, `IsEmpty (Diffeomorph …)`) and proved it from `exotic_four_sphere_exists` with standard axioms.
  - It replayed the target's 134,796 constants into a fresh kernel environment: OK in 766 s.
  - It found that `#print axioms` (`collectAxioms`) reads per-module axiom lists cached in the oleans (`exportedAxiomsExt`). Fixed in section 3.
- **Closures at the pin:** all six modules recompiled here against the replay's build: readings A, B, C, `Lemmas`, `Closure`, `ClosureSol`; 19 theorems, standard axioms.
  - New: `O161/closure/ClosureSolIntended.lean`. `A_other_intended` is reader A's third reading with the standard atlas named, proved outright from the solution, standard axioms.
- **Replay with the closures** (48568179480, `O161/replay_48568179480.log`): match, standard axioms, nanoda OK, leanchecker 24/24 (16:18Z), COVERAGE 8/9. **Verdict: DONE (statement level)**, written in `validation/EXTERNAL_O.md` row O161. The open one is reader A's `reading_other_structure`, which is false as written (proved by run 1228Z); its intended form is above.
- **Index:** the other seven claims of CONTENTS item 381 have no Lean statement. The 1228Z row already records this; confirmed by search (no Khovanov, Yamabe-invariant value or monoid statement anywhere in `OAI/`).

## 2. A2 (VP ≠ VNP): referee and verdict
- Re-replay 48570645028 (84b5446e): match, standard axioms, nanoda OK, leanchecker 4/4 (all four jobs `success`), COVERAGE 9/10. The open one is reader C's Corollary 1.2, proved false as written (reader error); its strict half is closed.
- Verdict: **DONE (statement level)**, written in `validation/EXTERNAL_A.md`.
- **Referee** (Opus, fresh, `A2/REFEREE.md`, Lean sanity checks `A2/Sanity.lean`): VERDICT no defect found.
  - `Statement.lean` uses standard definitions: fan-in-2 circuits with reuse and any constants; equality as formal polynomials, so small fields are not degenerate; VP bounds variables, degree and size; VNP is Valiant's.
  - `Beyond` is m^(c·(log₂ m)^(1/3)) < s and is superpolynomial (`exists_beyond_poly`). Non-vacuity checked.
  - Limits it found: c = 1/1600², so the bound is at most m² for log₂ m ≤ 64 (Sanity 6), and stays trivial until about m = 2^(10^20). The determinantal-complexity remark (N.6) is not formalized; the paper says so.
  - Gate note: `compare_decls` compares the five frozen theorem types. The definitions sit in `Statement`, a module both sides import, so they are the same constants by construction. Their meaning rests on the readers and the referee.

## 3. Annex LIV fixes
- **`compare_decls.lean`: axioms by a direct walk.** Lean's `collectAxioms` no longer walks imported bodies. It reads, for each imported constant, the axiom list that the defining module's own build cached in its olean. So the replay's "standard axioms" line rested on data the outside build produced.
  - Now every target and supplied definition is also walked through its type and value. Missing constants fail, and a walk list that differs from the cached list fails.
  - The loop has the shape of `module_axioms.lean`, which already runs under every outside toolchain; `setExporting` is not used.
  - Controls at the pin: an extra axiom fails both checks (`COMPARE FAILED: 2`); O-smoothpoincare passes both (132,908 constants).
  - nanoda already enforced the axiom whitelist independently, so no earlier verdict rested on the cache alone.
- **`pin_compile.sh` raises `vm.max_map_count`.** With 65,530, Lean failed on `ClosureSol` with "failed to read file '…/ConstructibleTopology.olean.private'". That reads like a broken cache, and one Mathlib module was rebuilt for nothing. The cause is the per-process map limit: all of Mathlib plus 2,546 outside modules, three olean parts each. The script now raises the limit, or warns.
- Experiment: the next replay's log shows an "axioms by direct walk" line per target; check that no line fails it on an older toolchain.

## Next
- Re-dispatch any line whose compare fails on the new walk; a failure is a gate result, not a pass.
- Run 1228Z's remaining Next: A3 eth closure (FinTM2 translator, or proofs that the readings are false), A4 readings, A5 lines, the CLOSURE QUEUE, lost shard O-gausssum 14.
- Prior-art and published-review comparison for O161 and A2, now that their verdicts are committed (blind rule lifted).
