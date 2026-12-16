Now: done; locks released 02:50Z; replays 49698109589, 49685731874, 49695099007, 49703429020, 49703447838 running.

# Run 2026-12-16T0027Z

Role: lock holder from 00:35Z (scheduled). Took over LOCK and EXTERNAL_LOCK from run 2026-12-12T0628Z, which died after
06:58Z on 2026-12-12 with no README; no run fired between then and this one. Environment: repository reachable; local
Lean 4.35 (ours) and 4.34.1 (OpenAI's pin, `/home/claude/pin`) installed; CI working (external.yml).

**THE RESULT:** parts 2 and 3 (the system on major AI science it did not make). OpenAI's release updates of 2026-12-12
and 2026-12-14 claim, with Lean, Schanuel's conjecture, abc, the extended Riemann hypothesis and Beal's conjecture.
**For Beal and Fermat's Last Theorem the system's verdict is DONE (statement level)**: three blind readers (Opus, Sonnet,
Haiku) each wrote the claim in Lean from the paper alone, each reading was proved equivalent to OpenAI's frozen statement,
and the proof replayed with standard axioms on nanoda and leanchecker (16/16 shards each). For RH, GRH, ERH, the three
classical forms of abc, the explicit abc bound, Schanuel (two forms) and e, π: every blind reading is closed in Lean
(both directions except the explicit bound); second-kernel replays pending.

**What can a scientist now trust without checking it themselves, that they could not before?** That OpenAI's Lean files
for Beal and FLT state exactly those theorems and are proved, as far as two independent kernels can tell; and that the
Lean statements of RH, GRH, ERH, abc and Schanuel say what the papers say (machine-checked equivalences with three
independent readings), which the one published check of the release explicitly left open. Also: which of the release's
index claims have no Lean behind them (O167).

**Weakest unchecked step:** the second kernel on ERH and abc (leanchecker, run 49698109589) and the whole replay of
Schanuel (49685731874); and the blind readings themselves: three same-vendor models, though they agreed on every claim.

## What we did
1. Recovered the dead run 0628Z: its adjudications applied to EXTERNAL_O (O44 DONE stands; O75, O105, O118, O125,
   O135, O140, O146 become NOT DONE).
2. `release_watch.py` found OpenAI's repository moved (families 382–385, 31 new challenges). Manifest lines O-beal,
   O-flt, O-erh, O-abc, O-schanuel dispatched before any reading (frozen proofs first); escape scan of each closure
   (no sorry, axiom, native_decide, implemented_by, extern).
3. Brief + verbatim excerpts committed, then three blind readers (12 claims each), readings committed alone.
4. Closure writers (four subagents + the orchestrator for Beal/FLT): `runs/2026-12-16T0027Z/O/bigclaims/closure/`.
   RHGRH, BealFLT, ABC, Schanuel: both directions for every reader. ERH: both directions, using the verbatim type of
   OpenAI's `dedekindZeta_criticalLine`, discharged in `ERHSol.lean` (compiled locally against the replay's build).
   ABCExplicit: frozen ⇒ reading. GRHAll: the frozen primitive GRH implies GRH for every Dirichlet character in the strip.
5. Our tool failed first: OpenAI's new challenges are Lean `module`s, `compare_decls.lean` read their theorems as
   axioms (KIND differs). Fixed with a control (annex LIV; PROMPT note). Also `dispatch.sh` now refuses LC_SHARDS > 32
   before dispatching (49684578297 failed in its list job).
6. Index gate, two readers: undisclosed gaps 385 Nagell–Ljunggren and signed Catalan, 383 Lang's geometric conjecture,
   382 Mumford–Tate for 1-motives; reader B: strong Bombieri–Lang comparator says nothing until E is shown proper.
7. After the verdicts: published reports read (EXTERNAL_O, "O162–O167 after the verdict").

## Measure
Reading claims closed in Lean this run: 36 of 36 (12 claims × 3 readers; frozen ⇒ reading), 33 of them also in the
converse direction (not the explicit abc bound); DONE rows +2 (O162, O163); undisclosed index gaps found: 4.

## Round 2 (02:15Z–02:40Z)
Family 382's next statements (π and odd zeta values over Q̄ and ℚ, Hoffman basis and per-weight bases, Zagier, four
exponentials and its strong form, logarithms, π with prime logarithms): new brief and excerpts committed, three blind
readers, readings committed alone, two closure writers: every reading closed in both directions (`O/zeta/closure/`),
except that the readers' Zagier readings meet the frozen `zagier_conjecture` only through OpenAI's private
`multiZeta_eq` (its MZVs use the reversed index order); they also follow from the frozen Hoffman basis outright. Rows
O168, O169; replays 49703429020, 49703447838.

## Replays
49684555138 (O-beal, O-flt PASSED with leanchecker 16/16 each; O-abc, O-erh failed on our tool; cancelled after);
49694040536 (all five with closures: PASSED match/axioms/nanoda/coverage; cancelled before leanchecker to free runners);
49698109589 (O-erh, O-abc, O-abc-eff, leanchecker 12 shards); 49697265895 (O-erh coverage of ERHSol);
49685731874 (O-schanuel; dispatched before the compare fix, so expect a compare FAIL and re-dispatch); 49695099007 (O-epi with closures PASSED, coverage 3/3; O-heckeartin, O-sharpabc, O-hoffman, O-padiclog PASSED match/axioms/nanoda; O-vojta running); 49703429020, 49703447838 (round 2).
